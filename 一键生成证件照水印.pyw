"""
证件照水印工具 V1.6.1
功能：
- 左侧滚轮上下滚动工具栏
- 右侧滚轮缩放预览图（滚轮向上放大，向下缩小）
- 鼠标拖拽平移已放大的图片
- 底部缩放滑块与滚轮联动
- 双击重置缩放和位置
- 所有参数支持手动输入
- 调色盘选择颜色
- 水印平铺/居中切换（支持网格、对角、交叉3种铺满模式）
- 水平/垂直偏移控制
- 优化的字体渲染，防止字形丢失
- 防抖处理，提升性能
- 键盘快捷键支持
- 高密度水印支持（0.2x-5.0x）
- 批量导入性能优化（缩略图缓存、异步加载）
"""

import sys
import os
import time
import math
import hashlib  # 添加缺失的导入
import threading
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import multiprocessing

# ==================== 隐藏终端 ====================
if sys.platform == "win32":
    try:
        import ctypes
        ctypes.windll.kernel32.FreeConsole()
    except:
        pass

# ==================== 高 DPI 适配 ====================
if sys.platform == "win32":
    try:
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except:
            pass

import tkinter as tk
from tkinter import ttk, filedialog, messagebox, colorchooser
from PIL import Image, ImageDraw, ImageFont, ImageTk, ImageFilter
import traceback


class WatermarkApp:
    def __init__(self, root):
        self.root = root
        self.root.title("证件照水印工具 V1.6.1")
        self.root.geometry("1200x700")
        self.root.minsize(900, 600)
        
        # ==================== 变量 ====================
        self.image_paths = []
        self.current_index = 0
        self.auto_play_running = False
        self.exporting = False
        self.preview_lock = threading.Lock()
        
        # 预览缩放与位置
        self.preview_scale = tk.DoubleVar(value=1.0)
        self.offset_x = tk.IntVar(value=0)
        self.offset_y = tk.IntVar(value=0)
        self._drag_data = {"x": 0, "y": 0, "start_x": 0, "start_y": 0}
        
        # 水印参数
        self.font_mode = tk.StringVar(value="scale")
        self.font_absolute = tk.IntVar(value=60)
        self.font_scale = tk.DoubleVar(value=1.2)
        self.opacity_var = tk.IntVar(value=120)
        self.angle_var = tk.IntVar(value=-30)
        self.spacing_var = tk.IntVar(value=120)  # 减小默认间距
        self.color_r = tk.IntVar(value=128)
        self.color_g = tk.IntVar(value=128)
        self.color_b = tk.IntVar(value=128)
        self.auto_wrap = tk.BooleanVar(value=True)
        self.wrap_length = tk.IntVar(value=15)
        self.tile_mode = tk.BooleanVar(value=True)
        self.tile_pattern = tk.StringVar(value="grid")
        self.offset_x_wm = tk.IntVar(value=0)
        self.offset_y_wm = tk.IntVar(value=0)
        self.density_var = tk.DoubleVar(value=1.5)  # 默认密度提高
        
        # 颜色预设
        self.color_presets = [
            ("灰色", 128, 128, 128),
            ("红色", 200, 50, 50),
            ("蓝色", 50, 100, 200),
            ("黑色", 0, 0, 0),
            ("白色", 255, 255, 255),
            ("绿色", 50, 180, 50),
        ]
        
        # 缓存和性能优化
        self.cached_watermarked_image = None
        self.cached_image_size = (0, 0)
        self._is_dragging = False
        self._update_after_id = None
        self._last_update_time = 0
        self._thumbnail_cache = {}  # 缩略图缓存
        self._preview_cache = {}  # 预览缓存
        
        # 历史记录
        self.history = []
        self.history_index = -1
        
        # 字体缓存
        self._font_cache = {}
        
        # 批量导入状态
        self._loading_images = False
        self._load_progress = 0
        
        self.setup_ui()
        self.bind_shortcuts()
        self.root.after(100, self.update_preview)
    
    # ==================== UI 布局 ====================
    def setup_ui(self):
        main_frame = ttk.Frame(self.root)
        main_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)
        main_frame.grid_rowconfigure(0, weight=1)
        main_frame.grid_columnconfigure(0, weight=1)
        main_frame.grid_columnconfigure(1, weight=3)
        
        # ===== 左侧面板 =====
        left_container = ttk.Frame(main_frame)
        left_container.grid(row=0, column=0, sticky="nsew", padx=(0, 5))
        left_container.grid_rowconfigure(0, weight=1)
        left_container.grid_columnconfigure(0, weight=1)
        
        self.left_canvas = tk.Canvas(left_container, highlightthickness=0, bg='#f0f0f0')
        left_scrollbar = ttk.Scrollbar(left_container, orient="vertical", command=self.left_canvas.yview)
        self.left_canvas.configure(yscrollcommand=left_scrollbar.set)
        
        self.left_canvas.grid(row=0, column=0, sticky="nsew")
        left_scrollbar.grid(row=0, column=1, sticky="ns")
        
        self.inner_frame = ttk.Frame(self.left_canvas, padding="5")
        self.canvas_window = self.left_canvas.create_window((0, 0), window=self.inner_frame, anchor="nw")
        
        self.inner_frame.bind("<Configure>", self.on_inner_frame_configure)
        self.left_canvas.bind("<Configure>", self.on_canvas_configure)
        
        # 左侧滚轮
        self.left_canvas.bind("<MouseWheel>", self.on_left_scroll)
        self.left_canvas.bind("<Button-4>", self.on_left_scroll)
        self.left_canvas.bind("<Button-5>", self.on_left_scroll)
        
        self.build_left_panel()
        
        # ===== 右侧预览面板 =====
        right_frame = ttk.Frame(main_frame)
        right_frame.grid(row=0, column=1, sticky="nsew", padx=(5, 0))
        right_frame.grid_rowconfigure(0, weight=1)
        right_frame.grid_columnconfigure(0, weight=1)
        
        preview_frame = ttk.LabelFrame(right_frame, text="👁️ 预览（滚轮缩放 · 拖拽平移 · 双击重置）", padding=8)
        preview_frame.grid(row=0, column=0, sticky="nsew")
        preview_frame.grid_rowconfigure(0, weight=1)
        preview_frame.grid_columnconfigure(0, weight=1)
        
        self.preview_canvas = tk.Canvas(preview_frame, bg='#f0f0f0', highlightthickness=1, highlightcolor='#ccc')
        self.preview_canvas.grid(row=0, column=0, sticky="nsew")
        
        # ===== 预览画布事件绑定 =====
        self.preview_canvas.bind("<MouseWheel>", self.on_preview_zoom)
        self.preview_canvas.bind("<Button-4>", self.on_preview_zoom)
        self.preview_canvas.bind("<Button-5>", self.on_preview_zoom)
        self.preview_canvas.bind("<Double-Button-1>", self.reset_view)
        self.preview_canvas.bind("<ButtonPress-1>", self.on_drag_start)
        self.preview_canvas.bind("<B1-Motion>", self.on_drag_move)
        self.preview_canvas.bind("<ButtonRelease-1>", self.on_drag_end)
        
        # ===== 底部缩放控制 =====
        zoom_frame = ttk.Frame(right_frame)
        zoom_frame.grid(row=1, column=0, sticky="ew", pady=(5, 0))
        
        ttk.Label(zoom_frame, text="缩放:").pack(side=tk.LEFT)
        
        self.zoom_slider = ttk.Scale(zoom_frame, from_=0.1, to=5.0, variable=self.preview_scale, orient=tk.HORIZONTAL)
        self.zoom_slider.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=5)
        self.zoom_slider.bind("<B1-Motion>", self.on_zoom_slider)
        self.zoom_slider.bind("<ButtonRelease-1>", self.on_zoom_slider)
        
        self.zoom_entry = ttk.Entry(zoom_frame, width=6, font=("", 9))
        self.zoom_entry.pack(side=tk.LEFT, padx=(0, 5))
        self.zoom_entry.insert(0, "1.00x")
        self.zoom_entry.bind("<Return>", self.on_zoom_entry)
        self.zoom_entry.bind("<FocusOut>", self.on_zoom_entry)
        
        ttk.Button(zoom_frame, text="重置", command=self.reset_view).pack(side=tk.LEFT)
        
        # 右下角信息
        info_frame = ttk.Frame(right_frame)
        info_frame.grid(row=2, column=0, sticky="ew", pady=(2, 0))
        self.preview_index_label = ttk.Label(info_frame, text="0 / 0", font=("", 9))
        self.preview_index_label.pack(side=tk.LEFT)
        self.zoom_info_label = ttk.Label(info_frame, text="", font=("", 9), foreground="gray")
        self.zoom_info_label.pack(side=tk.RIGHT)
    
    # ==================== 左侧面板内容 ====================
    def build_left_panel(self):
        inner = self.inner_frame
        
        # ----- 1. 图片管理 -----
        file_frame = ttk.LabelFrame(inner, text="📁 图片管理", padding=8)
        file_frame.pack(fill=tk.X, pady=(0, 8))
        
        ttk.Button(file_frame, text="选择单张图片", command=self.select_single_image).pack(fill=tk.X, pady=2)
        ttk.Button(file_frame, text="批量选择图片", command=self.select_batch_images).pack(fill=tk.X, pady=2)
        ttk.Button(file_frame, text="选择文件夹", command=self.select_folder).pack(fill=tk.X, pady=2)
        
        self.file_count_label = ttk.Label(file_frame, text="已选择: 0 张图片", font=("", 9, "bold"))
        self.file_count_label.pack(pady=4)
        
        ttk.Button(file_frame, text="🗑️ 清空列表", command=self.clear_images).pack(fill=tk.X, pady=2)
        
        # ----- 2. 水印文字 -----
        text_frame = ttk.LabelFrame(inner, text="✏️ 水印文字", padding=8)
        text_frame.pack(fill=tk.X, pady=(0, 8))
        
        self.text_widget = tk.Text(text_frame, height=3, width=30, wrap=tk.WORD, font=("", 10), relief=tk.SUNKEN, bd=1)
        self.text_widget.pack(fill=tk.X, pady=(0, 4))
        self.text_widget.insert("1.0", "仅供新生入学信息核对使用 他用无效")
        self.text_widget.bind("<KeyRelease>", self.on_text_change)
        
        wrap_tip = ttk.Label(text_frame, text="💡 手动换行请输入 \\n（例如：第一行\\n第二行）", font=("", 8), foreground="gray")
        wrap_tip.pack(anchor="w")
        
        wrap_frame = ttk.Frame(text_frame)
        wrap_frame.pack(fill=tk.X, pady=4)
        ttk.Checkbutton(wrap_frame, text="自动换行", variable=self.auto_wrap,
                        command=self.update_preview).pack(side=tk.LEFT)
        ttk.Label(wrap_frame, text="每行字数:").pack(side=tk.LEFT, padx=(10, 0))
        
        self.wrap_entry = ttk.Entry(wrap_frame, width=4, font=("", 9))
        self.wrap_entry.pack(side=tk.LEFT, padx=(0, 5))
        self.wrap_entry.insert(0, "15")
        self.wrap_entry.bind("<Return>", self.on_wrap_entry)
        self.wrap_entry.bind("<FocusOut>", self.on_wrap_entry)
        
        # ----- 3. 颜色设置 -----
        color_frame = ttk.LabelFrame(inner, text="🎨 颜色设置", padding=8)
        color_frame.pack(fill=tk.X, pady=(0, 8))
        
        preset_frame = ttk.Frame(color_frame)
        preset_frame.pack(fill=tk.X, pady=(0, 5))
        for name, r, g, b in self.color_presets:
            btn = tk.Button(preset_frame, text=name,
                           bg=f"#{r:02x}{g:02x}{b:02x}",
                           fg="white" if (r + g + b) < 384 else "black",
                           relief=tk.RAISED, bd=2, width=6,
                           command=lambda rr=r, gg=g, bb=b: self.set_color(rr, gg, bb))
            btn.pack(side=tk.LEFT, padx=2, pady=2)
        
        ttk.Button(color_frame, text="🎨 调色盘", command=self.choose_color).pack(pady=(0, 5))
        
        self._create_slider_with_entry(color_frame, "R:", self.color_r, 0, 255)
        self._create_slider_with_entry(color_frame, "G:", self.color_g, 0, 255)
        self._create_slider_with_entry(color_frame, "B:", self.color_b, 0, 255)
        
        # ----- 4. 样式设置 -----
        style_frame = ttk.LabelFrame(inner, text="⚙️ 样式设置", padding=8)
        style_frame.pack(fill=tk.X, pady=(0, 8))
        
        mode_frame = ttk.Frame(style_frame)
        mode_frame.pack(fill=tk.X, pady=2)
        ttk.Label(mode_frame, text="字体模式:").pack(side=tk.LEFT)
        ttk.Radiobutton(mode_frame, text="缩放倍率", variable=self.font_mode, value="scale",
                        command=self.update_preview).pack(side=tk.LEFT, padx=(5, 0))
        ttk.Radiobutton(mode_frame, text="绝对像素", variable=self.font_mode, value="absolute",
                        command=self.update_preview).pack(side=tk.LEFT, padx=(5, 0))
        
        self._create_slider_with_entry(style_frame, "倍率:", self.font_scale, 0.5, 5.0, is_float=True, label_suffix="x")
        self._create_slider_with_entry(style_frame, "像素:", self.font_absolute, 20, 300, label_suffix="px")
        
        self._create_slider_with_entry(style_frame, "透明度:", self.opacity_var, 10, 255)
        self._create_slider_with_entry(style_frame, "旋转:", self.angle_var, -90, 90, label_suffix="°")
        self._create_slider_with_entry(style_frame, "间距:", self.spacing_var, 30, 600)
        self._create_slider_with_entry(style_frame, "密度:", self.density_var, 0.2, 5.0, is_float=True, label_suffix="x")
        
        # ----- 5. 水印模式 -----
        tile_frame = ttk.LabelFrame(inner, text="🧩 水印模式", padding=8)
        tile_frame.pack(fill=tk.X, pady=(0, 8))
        
        ttk.Checkbutton(tile_frame, text="☑ 水印平铺（铺满整张图片）", 
                        variable=self.tile_mode, 
                        command=self.update_preview).pack(anchor="w")
        
        # 铺满模式选择
        pattern_frame = ttk.Frame(tile_frame)
        pattern_frame.pack(fill=tk.X, pady=5)
        ttk.Label(pattern_frame, text="铺满方式:").pack(side=tk.LEFT)
        ttk.Radiobutton(pattern_frame, text="网格", variable=self.tile_pattern, value="grid",
                        command=self.update_preview).pack(side=tk.LEFT, padx=(5, 0))
        ttk.Radiobutton(pattern_frame, text="对角", variable=self.tile_pattern, value="diagonal",
                        command=self.update_preview).pack(side=tk.LEFT, padx=(5, 0))
        ttk.Radiobutton(pattern_frame, text="交叉", variable=self.tile_pattern, value="cross",
                        command=self.update_preview).pack(side=tk.LEFT, padx=(5, 0))
        
        ttk.Label(tile_frame, text="取消勾选则只在图片中央显示单行水印", font=("", 8), foreground="gray").pack(anchor="w")
        
        offset_frame = ttk.Frame(tile_frame)
        offset_frame.pack(fill=tk.X, pady=5)
        self._create_slider_with_entry(offset_frame, "水平偏移:", self.offset_x_wm, -500, 500, label_suffix="px")
        self._create_slider_with_entry(offset_frame, "垂直偏移:", self.offset_y_wm, -500, 500, label_suffix="px")
        
        # ----- 6. 批量预览 -----
        preview_ctrl = ttk.LabelFrame(inner, text="📷 批量预览", padding=8)
        preview_ctrl.pack(fill=tk.X, pady=(0, 8))
        
        nav_frame = ttk.Frame(preview_ctrl)
        nav_frame.pack(fill=tk.X)
        ttk.Button(nav_frame, text="◀ 上一张", command=self.prev_preview).pack(side=tk.LEFT, padx=2)
        ttk.Button(nav_frame, text="下一张 ▶", command=self.next_preview).pack(side=tk.LEFT, padx=2)
        ttk.Button(nav_frame, text="▶ 自动轮播", command=self.toggle_auto_play).pack(side=tk.LEFT, padx=2)
        ttk.Button(nav_frame, text="⏹ 停止", command=self.stop_auto_play).pack(side=tk.LEFT, padx=2)
        
        self.preview_count_label = ttk.Label(preview_ctrl, text="0 / 0", font=("", 10, "bold"))
        self.preview_count_label.pack(pady=4)
        
        # ----- 7. 撤销/重做 -----
        undo_frame = ttk.LabelFrame(inner, text="↩️ 历史记录", padding=8)
        undo_frame.pack(fill=tk.X, pady=(0, 8))
        
        btn_frame = ttk.Frame(undo_frame)
        btn_frame.pack(fill=tk.X)
        ttk.Button(btn_frame, text="撤销", command=self.undo).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="重做", command=self.redo).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="重置参数", command=self.reset_params).pack(side=tk.LEFT, padx=2)
        
        # ----- 8. 导出 -----
        export_frame = ttk.LabelFrame(inner, text="💾 导出", padding=8)
        export_frame.pack(fill=tk.X, pady=(0, 8))
        
        ttk.Button(export_frame, text="📥 批量导出", command=self.batch_export, style="Accent.TButton").pack(fill=tk.X, pady=2)
        ttk.Label(export_frame, text="导出格式: JPG (高质量)", font=("", 8)).pack()
        
        self.progress = ttk.Progressbar(export_frame, mode='determinate')
        self.progress.pack(fill=tk.X, pady=4)
        self.status_label = ttk.Label(export_frame, text="就绪", font=("", 9))
        self.status_label.pack()
        
        ttk.Frame(inner, height=10).pack()
    
    # ==================== 键盘快捷键 ====================
    def bind_shortcuts(self):
        self.root.bind('<Left>', lambda e: self.prev_preview())
        self.root.bind('<Right>', lambda e: self.next_preview())
        self.root.bind('<space>', lambda e: self.toggle_auto_play())
        self.root.bind('<Control-z>', lambda e: self.undo())
        self.root.bind('<Control-y>', lambda e: self.redo())
        self.root.bind('<Control-r>', lambda e: self.reset_params())
    
    # ==================== 滑块 + 输入框控件 ====================
    def _create_slider_with_entry(self, parent, label, variable, from_, to_, is_float=False, label_suffix=""):
        frame = ttk.Frame(parent)
        frame.pack(fill=tk.X, pady=2)
        
        if label:
            ttk.Label(frame, text=label, width=10 if len(label) > 4 else 6).pack(side=tk.LEFT)
        
        slider = ttk.Scale(frame, from_=from_, to_=to_, variable=variable, orient=tk.HORIZONTAL)
        slider.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=5)
        
        entry = ttk.Entry(frame, width=6, font=("", 9))
        entry.pack(side=tk.LEFT, padx=(0, 3))
        
        def update_entry(*args):
            if is_float:
                entry.delete(0, tk.END)
                entry.insert(0, f"{variable.get():.2f}")
            else:
                entry.delete(0, tk.END)
                entry.insert(0, f"{variable.get()}")
        
        variable.trace_add("write", update_entry)
        
        def on_entry_enter(event):
            try:
                val = entry.get().strip()
                if is_float:
                    val = float(val)
                    val = max(from_, min(to_, val))
                    variable.set(val)
                else:
                    val = int(float(val))
                    val = max(int(from_), min(int(to_), val))
                    variable.set(val)
                update_entry()
                self.update_preview()
            except:
                update_entry()
        
        entry.bind("<Return>", on_entry_enter)
        entry.bind("<FocusOut>", on_entry_enter)
        
        def on_slider_drag(event):
            self.update_preview()
        
        slider.bind("<B1-Motion>", on_slider_drag)
        slider.bind("<ButtonRelease-1>", on_slider_drag)
        
        update_entry()
    
    # ==================== 滚动事件 ====================
    def on_inner_frame_configure(self, event):
        self.left_canvas.configure(scrollregion=self.left_canvas.bbox("all"))
    
    def on_canvas_configure(self, event):
        self.left_canvas.itemconfig(self.canvas_window, width=event.width)
    
    def on_left_scroll(self, event):
        if event.num == 4:
            self.left_canvas.yview_scroll(-1, "units")
        elif event.num == 5:
            self.left_canvas.yview_scroll(1, "units")
        else:
            self.left_canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
    
    # ==================== 预览滚轮缩放 ====================
    def on_preview_zoom(self, event):
        if not self.image_paths or self.cached_watermarked_image is None:
            return
        
        if hasattr(event, 'num'):
            delta = 1 if event.num == 4 else -1
        else:
            delta = 1 if event.delta > 0 else -1
        
        if delta > 0:
            new_scale = self.preview_scale.get() * 1.1
        else:
            new_scale = self.preview_scale.get() / 1.1
        
        new_scale = max(0.1, min(5.0, new_scale))
        self.preview_scale.set(new_scale)
        self.update_zoom_display()
        self.render_preview(self.cached_watermarked_image)
    
    # ==================== 缩放滑块 ====================
    def on_zoom_slider(self, event):
        self.update_zoom_display()
        self.render_preview(self.cached_watermarked_image)
    
    def on_zoom_entry(self, event):
        try:
            val = self.zoom_entry.get().strip().replace("x", "")
            val = float(val)
            val = max(0.1, min(5.0, val))
            self.preview_scale.set(val)
            self.update_zoom_display()
            self.render_preview(self.cached_watermarked_image)
        except:
            self.update_zoom_display()
    
    def update_zoom_display(self):
        self.zoom_entry.delete(0, tk.END)
        self.zoom_entry.insert(0, f"{self.preview_scale.get():.2f}x")
        self.zoom_info_label.config(text=f"缩放: {self.preview_scale.get():.2f}x")
    
    # ==================== 拖拽平移 ====================
    def on_drag_start(self, event):
        if not self.image_paths or self.cached_watermarked_image is None:
            return
        self._drag_data["x"] = event.x
        self._drag_data["y"] = event.y
        self._drag_data["start_x"] = self.offset_x.get()
        self._drag_data["start_y"] = self.offset_y.get()
        self._is_dragging = True
    
    def on_drag_move(self, event):
        if not self._is_dragging:
            return
        dx = event.x - self._drag_data["x"]
        dy = event.y - self._drag_data["y"]
        self.offset_x.set(self._drag_data["start_x"] + dx)
        self.offset_y.set(self._drag_data["start_y"] + dy)
        self.render_preview(self.cached_watermarked_image)
    
    def on_drag_end(self, event):
        self._is_dragging = False
    
    def reset_view(self, event=None):
        self.preview_scale.set(1.0)
        self.offset_x.set(0)
        self.offset_y.set(0)
        self.update_zoom_display()
        if self.cached_watermarked_image is not None:
            self.render_preview(self.cached_watermarked_image)
    
    # ==================== 渲染预览 ====================
    def render_preview(self, img):
        try:
            self.root.update_idletasks()
            canvas_width = self.preview_canvas.winfo_width()
            canvas_height = self.preview_canvas.winfo_height()
            
            if canvas_width < 10:
                canvas_width = 800
                canvas_height = 600
            
            img_width, img_height = img.size
            
            scale_x = canvas_width / img_width
            scale_y = canvas_height / img_height
            base_scale = min(scale_x, scale_y, 1.0) * 0.92
            total_scale = base_scale * self.preview_scale.get()
            
            new_width = max(10, int(img_width * total_scale))
            new_height = max(10, int(img_height * total_scale))
            
            img_resized = img.resize((new_width, new_height), Image.Resampling.BILINEAR)
            self.tk_image = ImageTk.PhotoImage(img_resized)
            
            self.preview_canvas.delete("all")
            
            x = (canvas_width - new_width) // 2 + self.offset_x.get()
            y = (canvas_height - new_height) // 2 + self.offset_y.get()
            
            self.preview_canvas.create_image(x, y, anchor=tk.NW, image=self.tk_image)
            
            self.update_zoom_display()
            
        except Exception as e:
            print(f"渲染预览错误: {e}")
    
    # ==================== 核心功能 ====================
    def set_text(self, text):
        self.text_widget.delete("1.0", tk.END)
        self.text_widget.insert("1.0", text)
        self.update_preview()
    
    def on_text_change(self, event):
        self.update_preview()
    
    def on_wrap_entry(self, event):
        try:
            val = int(self.wrap_entry.get())
            val = max(1, min(50, val))
            self.wrap_length.set(val)
            self.update_preview()
        except:
            self.wrap_entry.delete(0, tk.END)
            self.wrap_entry.insert(0, str(self.wrap_length.get()))
    
    def set_color(self, r, g, b):
        self.color_r.set(r)
        self.color_g.set(g)
        self.color_b.set(b)
        self.update_preview()
    
    def choose_color(self):
        color = colorchooser.askcolor(title="选择水印颜色", 
                                      color=(self.color_r.get(), self.color_g.get(), self.color_b.get()))
        if color and color[0]:
            r, g, b = int(color[0][0]), int(color[0][1]), int(color[0][2])
            self.set_color(r, g, b)
    
    def get_watermark_text(self):
        raw = self.text_widget.get("1.0", tk.END).strip()
        if not raw:
            return ""
        
        if "\\n" in raw:
            lines = []
            for part in raw.split("\\n"):
                lines.append(part)
            return "\n".join(lines)
        
        if self.auto_wrap.get():
            max_len = self.wrap_length.get()
            lines = []
            for i in range(0, len(raw), max_len):
                lines.append(raw[i:i+max_len])
            return "\n".join(lines)
        
        return raw
    
    def get_font_size(self, img_width):
        base = max(20, img_width // 25)
        if self.font_mode.get() == "scale":
            return max(12, int(base * self.font_scale.get()))
        else:
            return max(12, self.font_absolute.get())
    
    def get_font(self, size):
        cache_key = f"{size}"
        if cache_key in self._font_cache:
            return self._font_cache[cache_key]
        
        font_paths = [
            "C:/Windows/Fonts/simsun.ttc",
            "C:/Windows/Fonts/msyh.ttc",
            "C:/Windows/Fonts/simhei.ttf",
            "C:/Windows/Fonts/arial.ttf",
            "/System/Library/Fonts/PingFang.ttc",
            "/System/Library/Fonts/STHeiti Light.ttc",
            "/usr/share/fonts/truetype/wqy/wqy-microhei.ttc",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        ]
        
        for fp in font_paths:
            if os.path.exists(fp):
                try:
                    font = ImageFont.truetype(fp, size)
                    self._font_cache[cache_key] = font
                    return font
                except:
                    continue
        
        try:
            font = ImageFont.truetype(None, size)
            self._font_cache[cache_key] = font
            return font
        except:
            font = ImageFont.load_default()
            self._font_cache[cache_key] = font
            return font
    
    def create_watermark_text(self, text, font_size, color, angle):
        render_scale = 1.5
        render_size = int(font_size * render_scale)
        
        font = self.get_font(render_size)
        
        temp_img = Image.new("RGBA", (10, 10), (0, 0, 0, 0))
        temp_draw = ImageDraw.Draw(temp_img)
        bbox = temp_draw.textbbox((0, 0), text, font=font)
        text_width = bbox[2] - bbox[0]
        text_height = bbox[3] - bbox[1]
        
        padding = render_size // 2
        canvas_width = text_width + padding * 2
        canvas_height = text_height + padding * 2
        
        text_img = Image.new("RGBA", (canvas_width, canvas_height), (0, 0, 0, 0))
        text_draw = ImageDraw.Draw(text_img)
        
        text_draw.text((padding - bbox[0], padding - bbox[1]), text, fill=color, font=font)
        
        if angle != 0:
            text_img = text_img.rotate(angle, expand=True, resample=Image.Resampling.BICUBIC)
        
        final_width = max(1, int(text_img.width / render_scale))
        final_height = max(1, int(text_img.height / render_scale))
        text_img = text_img.resize((final_width, final_height), Image.Resampling.LANCZOS)
        
        return text_img
    
    def get_watermarked_image(self, image_path):
        cache_key = f"{image_path}_{self._get_params_hash()}"
        if cache_key in self._preview_cache:
            return self._preview_cache[cache_key]
        
        img = Image.open(image_path).convert("RGBA")
        width, height = img.size
        
        watermark = Image.new("RGBA", img.size, (255, 255, 255, 0))
        
        text = self.get_watermark_text()
        if not text:
            result = img.convert("RGB")
            self._preview_cache[cache_key] = result
            return result
        
        font_size = self.get_font_size(width)
        opacity = self.opacity_var.get()
        angle = self.angle_var.get()
        spacing_base = self.spacing_var.get()
        density = self.density_var.get()
        color = (self.color_r.get(), self.color_g.get(), self.color_b.get(), opacity)
        offset_x = self.offset_x_wm.get()
        offset_y = self.offset_y_wm.get()
        
        spacing = max(10, int(spacing_base / density))
        
        watermark_text = self.create_watermark_text(text, font_size, color, angle)
        text_width = watermark_text.width
        text_height = watermark_text.height
        
        if self.tile_mode.get():
            pattern = self.tile_pattern.get()
            
            if pattern == "grid":
                x_step = max(text_width // 2, text_width + spacing)
                y_step = max(text_height // 2, text_height + spacing)
                
                x_positions = list(range(-text_width, width + text_width, x_step))
                y_positions = list(range(-text_height, height + text_height, y_step))
                
                if x_positions[0] > 0:
                    x_positions.insert(0, x_positions[0] - x_step)
                if y_positions[0] > 0:
                    y_positions.insert(0, y_positions[0] - y_step)
                
                for x in x_positions:
                    for y in y_positions:
                        watermark.paste(watermark_text, (int(x + offset_x), int(y + offset_y)), watermark_text)
                        
            elif pattern == "diagonal":
                diagonal_spacing = max(text_width // 2, int(spacing * 1.2))
                for i in range(-height, width + height, diagonal_spacing):
                    watermark.paste(watermark_text, (int(i + offset_x), int(i + offset_y)), watermark_text)
                    watermark.paste(watermark_text, (int(i + offset_x), int(height - i + offset_y)), watermark_text)
                    
            elif pattern == "cross":
                x_step = max(text_width // 2, text_width + spacing)
                y_step = max(text_height // 2, text_height + spacing)
                
                x_positions = list(range(-text_width, width + text_width, x_step))
                y_positions = list(range(-text_height, height + text_height, y_step))
                
                for x in x_positions:
                    for y in y_positions:
                        watermark.paste(watermark_text, (int(x + offset_x), int(y + offset_y)), watermark_text)
                
                diagonal_spacing = max(text_width // 2, int(spacing * 1.5))
                for i in range(-height, width + height, diagonal_spacing):
                    watermark.paste(watermark_text, (int(i + offset_x), int(i + offset_y)), watermark_text)
                    watermark.paste(watermark_text, (int(i + offset_x), int(height - i + offset_y)), watermark_text)
        else:
            x = (width - watermark_text.width) // 2 + offset_x
            y = (height - watermark_text.height) // 2 + offset_y
            watermark.paste(watermark_text, (x, y), watermark_text)
        
        combined = Image.alpha_composite(img, watermark)
        
        if img.mode == "RGBA" and img.getchannel("A").getextrema()[0] == 0:
            result = combined
        else:
            result = combined.convert("RGB")
        
        if len(self._preview_cache) > 10:
            first_key = next(iter(self._preview_cache))
            del self._preview_cache[first_key]
        self._preview_cache[cache_key] = result
        
        return result
    
    def _get_params_hash(self):
        params = (
            self.get_watermark_text(),
            self.font_mode.get(),
            self.font_scale.get(),
            self.font_absolute.get(),
            self.opacity_var.get(),
            self.angle_var.get(),
            self.spacing_var.get(),
            self.density_var.get(),
            self.color_r.get(),
            self.color_g.get(),
            self.color_b.get(),
            self.tile_mode.get(),
            self.tile_pattern.get(),
            self.offset_x_wm.get(),
            self.offset_y_wm.get(),
        )
        return hashlib.md5(str(params).encode()).hexdigest()
    
    # ==================== 历史记录 ====================
    def save_state(self):
        state = {
            'text': self.text_widget.get("1.0", tk.END),
            'color': (self.color_r.get(), self.color_g.get(), self.color_b.get()),
            'font_mode': self.font_mode.get(),
            'font_scale': self.font_scale.get(),
            'font_absolute': self.font_absolute.get(),
            'opacity': self.opacity_var.get(),
            'angle': self.angle_var.get(),
            'spacing': self.spacing_var.get(),
            'density': self.density_var.get(),
            'tile_mode': self.tile_mode.get(),
            'tile_pattern': self.tile_pattern.get(),
            'offset_x': self.offset_x_wm.get(),
            'offset_y': self.offset_y_wm.get(),
        }
        
        self.history = self.history[:self.history_index + 1]
        self.history.append(state)
        self.history_index += 1
        
        if len(self.history) > 50:
            self.history.pop(0)
            self.history_index -= 1
    
    def restore_state(self, state):
        self.text_widget.delete("1.0", tk.END)
        self.text_widget.insert("1.0", state['text'].strip())
        
        self.color_r.set(state['color'][0])
        self.color_g.set(state['color'][1])
        self.color_b.set(state['color'][2])
        
        self.font_mode.set(state['font_mode'])
        self.font_scale.set(state['font_scale'])
        self.font_absolute.set(state['font_absolute'])
        self.opacity_var.set(state['opacity'])
        self.angle_var.set(state['angle'])
        self.spacing_var.set(state['spacing'])
        self.density_var.set(state['density'])
        self.tile_mode.set(state['tile_mode'])
        self.tile_pattern.set(state['tile_pattern'])
        self.offset_x_wm.set(state['offset_x'])
        self.offset_y_wm.set(state['offset_y'])
        
        self.update_preview()
    
    def undo(self):
        if self.history_index > 0:
            self.history_index -= 1
            self.restore_state(self.history[self.history_index])
    
    def redo(self):
        if self.history_index < len(self.history) - 1:
            self.history_index += 1
            self.restore_state(self.history[self.history_index])
    
    def reset_params(self):
        self.text_widget.delete("1.0", tk.END)
        self.text_widget.insert("1.0", "仅供新生入学信息核对使用 他用无效")
        
        self.font_mode.set("scale")
        self.font_scale.set(1.2)
        self.font_absolute.set(60)
        self.opacity_var.set(120)
        self.angle_var.set(-30)
        self.spacing_var.set(120)
        self.density_var.set(1.5)
        self.color_r.set(128)
        self.color_g.set(128)
        self.color_b.set(128)
        self.tile_mode.set(True)
        self.tile_pattern.set("grid")
        self.offset_x_wm.set(0)
        self.offset_y_wm.set(0)
        
        self._preview_cache.clear()
        self.update_preview()
    
    # ==================== 预览（带防抖） ====================
    def update_preview(self, *args):
        if not self.image_paths or self.current_index >= len(self.image_paths):
            return
        
        if self._update_after_id:
            self.root.after_cancel(self._update_after_id)
        
        self._update_after_id = self.root.after(150, self._do_update_preview)
    
    def _do_update_preview(self):
        with self.preview_lock:
            try:
                path = self.image_paths[self.current_index]
                
                self.status_label.config(text="生成预览中...", foreground="blue")
                self.root.update_idletasks()
                
                img = self.get_watermarked_image(path)
                self.cached_watermarked_image = img
                
                self.render_preview(img)
                
                total = len(self.image_paths)
                self.preview_count_label.config(text=f"{self.current_index + 1} / {total}")
                self.preview_index_label.config(text=f"{self.current_index + 1} / {total}")
                
                r, g, b = self.color_r.get(), self.color_g.get(), self.color_b.get()
                if r > 230 and g > 230 and b > 230:
                    self.status_label.config(text="⚠️ 水印颜色接近白色，可能看不清！", foreground="orange")
                else:
                    self.status_label.config(text="就绪", foreground="black")
                
                if self.history_index == -1 or self._should_save_state():
                    self.save_state()
                
            except Exception as e:
                print(f"预览错误: {e}")
                traceback.print_exc()
                self.status_label.config(text=f"❌ 预览错误: {str(e)[:30]}", foreground="red")
    
    def _should_save_state(self):
        if not self.history:
            return True
        
        current_state = self.history[self.history_index]
        return (current_state['text'] != self.text_widget.get("1.0", tk.END) or
                current_state['opacity'] != self.opacity_var.get() or
                current_state['angle'] != self.angle_var.get() or
                current_state['density'] != self.density_var.get())
    
    # ==================== 图片管理（优化版） ====================
    def select_single_image(self):
        path = filedialog.askopenfilename(
            title="选择图片",
            filetypes=[("图片文件", "*.jpg *.jpeg *.png *.bmp *.webp")]
        )
        if path:
            self.image_paths = [path]
            self.current_index = 0
            self.file_count_label.config(text=f"已选择: 1 张图片")
            self.reset_view()
            self.cached_watermarked_image = None
            self._preview_cache.clear()
            self.update_preview()
    
    def select_batch_images(self):
        paths = filedialog.askopenfilenames(
            title="批量选择图片",
            filetypes=[("图片文件", "*.jpg *.jpeg *.png *.bmp *.webp")]
        )
        if paths:
            self._load_images_async(list(paths))
    
    def select_folder(self):
        folder = filedialog.askdirectory(title="选择图片文件夹")
        if folder:
            threading.Thread(target=self._scan_folder_async, args=(folder,), daemon=True).start()
    
    def _scan_folder_async(self, folder):
        self.status_label.config(text="正在扫描文件夹...", foreground="blue")
        self.root.update_idletasks()
        
        try:
            paths = []
            extensions = ['*.jpg', '*.jpeg', '*.png', '*.bmp', '*.webp']
            for ext in extensions:
                paths.extend(Path(folder).rglob(ext))
            
            valid_paths = []
            for p in paths:
                if p.is_file():
                    try:
                        with Image.open(p) as img:
                            img.verify()
                        valid_paths.append(str(p))
                    except:
                        pass
            
            self.root.after(0, lambda: self._load_images_async(valid_paths))
        except Exception as e:
            self.root.after(0, lambda: self.status_label.config(
                text=f"❌ 扫描失败: {str(e)[:30]}", foreground="red"))
    
    def _load_images_async(self, paths):
        if not paths:
            messagebox.showinfo("提示", "未找到有效图片")
            return
        
        self._loading_images = True
        self.status_label.config(text=f"加载中... 0/{len(paths)}", foreground="blue")
        
        def load():
            self.image_paths = paths
            self.current_index = 0
            
            if paths:
                try:
                    with Image.open(paths[0]) as img:
                        img.thumbnail((200, 200))
                except:
                    pass
            
            self.root.after(0, self._on_images_loaded)
        
        threading.Thread(target=load, daemon=True).start()
    
    def _on_images_loaded(self):
        self._loading_images = False
        self.file_count_label.config(text=f"已选择: {len(self.image_paths)} 张图片")
        self.reset_view()
        self.cached_watermarked_image = None
        self._preview_cache.clear()
        self.status_label.config(text="就绪", foreground="black")
        self.update_preview()
    
    def clear_images(self):
        if self.exporting:
            self.exporting = False
        self.image_paths = []
        self.current_index = 0
        self.cached_watermarked_image = None
        self._preview_cache.clear()
        self._thumbnail_cache.clear()
        self.file_count_label.config(text="已选择: 0 张图片")
        self.preview_canvas.delete("all")
        self.preview_count_label.config(text="0 / 0")
        self.preview_index_label.config(text="0 / 0")
        self.status_label.config(text="就绪", foreground="black")
    
    # ==================== 批量预览控制 ====================
    def prev_preview(self):
        if self.image_paths and not self._loading_images:
            self.current_index = (self.current_index - 1) % len(self.image_paths)
            self.reset_view()
            self.cached_watermarked_image = None
            self._preview_cache.clear()
            self.update_preview()
    
    def next_preview(self):
        if self.image_paths and not self._loading_images:
            self.current_index = (self.current_index + 1) % len(self.image_paths)
            self.reset_view()
            self.cached_watermarked_image = None
            self._preview_cache.clear()
            self.update_preview()
    
    def toggle_auto_play(self):
        if self.auto_play_running:
            self.stop_auto_play()
        else:
            self.auto_play_running = True
            self.auto_play()
    
    def stop_auto_play(self):
        self.auto_play_running = False
    
    def auto_play(self):
        if not self.auto_play_running:
            return
        self.next_preview()
        self.root.after(1200, self.auto_play)
    
    # ==================== 批量导出（优化版） ====================
    def batch_export(self):
        if not self.image_paths:
            messagebox.showwarning("提示", "请先选择图片")
            return
        
        output_dir = filedialog.askdirectory(title="选择导出文件夹")
        if not output_dir:
            return
        
        if self.exporting:
            return
        
        self.exporting = True
        self.progress['value'] = 0
        self.progress['maximum'] = len(self.image_paths)
        self.status_label.config(text="正在处理...", foreground="blue")
        
        self._preview_cache.clear()
        
        def process():
            failed = []
            completed = 0
            
            max_workers = min(2, multiprocessing.cpu_count())
            
            def process_single(path):
                try:
                    img = self.get_watermarked_image(path)
                    filename = os.path.basename(path)
                    name, ext = os.path.splitext(filename)
                    output_path = os.path.join(output_dir, f"{name}_watermarked.jpg")
                    img.save(output_path, quality=95)
                    return None
                except Exception as e:
                    return (os.path.basename(path), str(e))
            
            with ThreadPoolExecutor(max_workers=max_workers) as executor:
                futures = {executor.submit(process_single, path): path 
                          for path in self.image_paths}
                
                for future in futures:
                    if not self.exporting:
                        break
                    result = future.result()
                    if result:
                        failed.append(result)
                    completed += 1
                    self.progress['value'] = completed
                    self.status_label.config(text=f"处理中: {completed}/{len(self.image_paths)}")
                    self.root.update_idletasks()
                    
                    if completed % 5 == 0:
                        self._preview_cache.clear()
            
            self.exporting = False
            self._preview_cache.clear()
            
            if failed:
                self.status_label.config(text=f"⚠️ 完成，{len(failed)} 张失败", foreground="orange")
                msg = "\n".join([f"{f[0]}: {f[1]}" for f in failed[:5]])
                if len(failed) > 5:
                    msg += f"\n... 等 {len(failed)} 张"
                messagebox.showwarning("部分失败", f"以下图片处理失败:\n{msg}")
            else:
                self.status_label.config(text=f"✅ 完成! 共 {len(self.image_paths)} 张", foreground="green")
                messagebox.showinfo("完成", f"所有图片已导出到:\n{output_dir}")
        
        threading.Thread(target=process, daemon=True).start()


# ==================== 启动 ====================
if __name__ == "__main__":
    root = tk.Tk()
    style = ttk.Style()
    style.configure("Accent.TButton", font=("", 10, "bold"))
    app = WatermarkApp(root)
    root.mainloop()