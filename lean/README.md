# Sudoku 形式化（Lean 4）

配套《数独魔法蛇：头为什么一定会碰到尾巴》— 定理 1（`IsRowCol w → Closed w`）专题的 Lean 源码。

- 工具链：`leanprover/lean4:v4.36.0`（见 `lean-toolchain`）
- 仅依赖 Lean 核心库，不依赖 mathlib
- 构建：`lake build`
- 硬约束：无 `sorry`、无 `axiom`、无 `native_decide`；不枚举 2160 条走法（枚举上限 30 个具体对象）

## 状态（如实）

- 已机器验证：`Sudoku/HalfClose.lean` 的推导链——置换矩阵结构 → 每类行号/列号和为 15 → 缺口段望远镜相消 → `md ≤ 5` → 首尾异色 ⇒ `md` 为奇数 → 合起来 `¬Closed ⇒ md ∈ {3,5}`。
- 仍缺一步：与定理等价的补步 G（不存在满足行列规则、使首尾距离 = 3 或 5 的走法）。这一步没有在 Lean 中证完，代码与文档都没有当成已证。

## 主要模块

- `Sudoku/Defs.lean`：`Walk`、格坐标、数字、`IsSudoku` 等定义
- `Sudoku/ClassMatrix.lean`：数字类的置换矩阵结构
- `Sudoku/HalfClose.lean`：定理 1 的推导骨架（本轮新增）
- `Sudoku/OrbitDistinct.lean`：30 条环的边集掩码互异性（推导化，不枚举 2160）
- 其余：旋转、跨越计数、30 条环数据等基础设施
