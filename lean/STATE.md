# Lean 形式化工程进度

## 环境
- Lean 4.36.0 (`leanprover/lean4:v4.36.0`)，lake 5.0.0
- 路径：`export PATH=/home/user/.elan/bin:$PATH`（**`$HOME` 版本不可靠**，用绝对路径）
- 工程：`/home/user/user/lean`，包名 `Sudoku`，**不引 mathlib**（核心库 + `Std`）
- 构建：`cd /home/user/user/lean && lake build` → **36 jobs, 成功**
- 单文件：`lake env lean Sudoku/X.lean`（新文件若被 import，须先 `lake build Sudoku.X`）

## 硬约束（用户指定）
1. **禁止枚举 2160 条走法**；只允许 ≤30 种情形的分类讨论，其余必须推导。
2. 智能体团队协作，lead 统筹（本轮最多再派 2 个 subagent）。
3. 主机每几分钟重启：进度写本文件，重启后先读它。
4. 完成标准：`lake build` 通过、定理**无 `sorry`**。
5. **不用音频**（本任务完全不要音频）。

## 定理清单与真实状态

| # | 定理 | 文件 | 状态 |
|---|------|------|------|
| 1 | 数独约束 ⇒ 走法闭合 | `Closure.lean` | ❌ **未形式化**（仅有假设层 + 同色引理；无 axiom 占位） |
| 2 | 72 重群作用机制 | `Rotate.lean` `Orbit.lean` `Count.lean` | ✅ **群作用已完全形式化**：`Walk`+`Closed`+**`IsSudoku`** 均保持（`rotate_isSudoku`/`reverse_isSudoku`）、周期 36、36 个旋转两两不同、反向非恒等；核心是 `countAtPos_comp`（`CountAt` 对下标置换不变） |
| 2' | `2160 = 30 × 72` 的计数 | — | ❌ 依赖定理 4 的分类 |
| 3 | 循环穿越中线次数为偶 | `Crossing.lean` | ✅ **完全形式化**（`crossingsCyclic_even`，无额外假设） |
| 4 | `N2=18, N4=12` 合计 30 | — | ❌ **未形式化**（有限分类，尚未具象化 30 条环） |
| 5 | 相邻配/嵌套配各 6 | — | ❌ **未形式化**（有限分类） |

**全库零 `sorry`、零 `axiom`、零 `native_decide`、零编译器警告**（`grep` / `lake build` 已验证）。
未完成项一律**不作假设、不留占位**，在 `NOTES.md` 第 6 节逐条声明。

## 模块清单（全部编译通过）

| 文件 | 行数 | 内容 |
|---|---|---|
| `Sudoku/Defs.lean` | 96 | `Cell`、`Adj`、`Walk`、`digit`、`CountAt`、`IsTransversal`、`IsSudoku`、`Closed`、`crossings`、`Loop` |
| `Sudoku/Basic.lean` | 91 | `parity`、`parity_adj`、`parity_step`（颜色被下标完全钉死）、`digit_add_six` |
| `Sudoku/DigitClass.lean` | 45 | `digit_eq_iff`、`mod6_factors`、**`same_digit_same_parity`**（同数字同色 ⇒ 每条横截线单色） |
| `Sudoku/CountLemmas.lean` | 147 | `filter_length_le_of_imp`、**`sixSteps`**、`countAt_eq`、`countAt_le_six`、`countAt_mono`、**`nodup_map`**、**`perm_map_finRange`**、**`CountAtPos`**、`countAt_eq_pos`、**`countAtPos_comp`** |
| `Sudoku/Closure.lean` | 44 | `IsRow`/`IsCol`/`IsRowCol`/`IsBox`、`isSudoku_iff`、`isRowCol_of_sudoku` |
| `Sudoku/Rotate.lean` | 137 | `rotStep`、`rotIdx`（`(i+k)%36`）、单射/满射、`adj_rotStep`、`rotatePos_*` |
| `Sudoku/Orbit.lean` | 127 | `revIdx`、`reversePos_*`、`rotatePos_mod/add/inj_on`、`reversePos_involutive/ne_self` |
| `Sudoku/Crossing.lean` | 182 | `halfVal`、`changesOn_parity`、`halfSeq`、`crossings_eq_changesOn`、`crossings_mod_two`、**`crossingsCyclic`**、**`crossingsCyclic_even`**、`half_exists_two` |
| `Sudoku/Count.lean` | 182 | `rotateWalk`/`reverseWalk` 打包接口、`rotateWalk_closed`、`rotateWalk_mod`、`rotateWalk_inj_on`、`shiftD`/`revD`、`digit_*_iff`、`countAt_rotateWalk`/`countAt_reverseWalk`、**`rotate_isSudoku`**、**`reverse_isSudoku`** |
| `Sudoku.lean` | 19 | 汇总 import 全部 9 个模块 |
| `NOTES.md` | 264 | 自然语言讲解 + 形式化边界总表 |

## 已证核心结论（可直接引用）

1. `parity_step`：`parity (w.pos i) = (parity (w.pos 0) + i) % 2` —— 颜色序列唯一确定。
2. `same_digit_same_parity`：数字 `d` 占下标 `d, d+6, …, d+30`，间隔 6 为偶 ⇒ **6 格同色**。
3. `sixSteps`：每个数字恰占 6 个位置（`decide +revert` 于 36 个下标，属允许范围）。
4. `rotatePos_inj_on`：**36 个旋转两两不同**（固定首格 ⇒ 由 `pos` 单射固定全体）。
5. `reversePos_ne_self`：反向永不等于原走法。
6. `crossingsCyclic_even`：**循环**穿越次数恒为偶（无假设）。
   `crossings_mod_two` 给出精确版本：`crossings w % 2 = (首尾异侧 ? 1 : 0)`。
7. **`countAtPos_comp`**：`CountAt` 对 `Fin 36` 的任意下标置换不变（数字类可同步重标号）—— 这是群作用落到数独走法上的枢纽。
8. **`rotate_isSudoku` / `reverse_isSudoku`**：旋转与反向保持 `IsSudoku`，故 `Z/36 × Z/2` 作用在**闭合数独走法**上。

## 已推翻的错误说法（不得再写入讲稿/文档）

- ❌ “每 6 步恰好填满一个小宫”
- ❌ “block lemma”
- ❌ “穿越次数必为奇数”
- ❌ “穿越次数恒为偶数（对非循环计数）” —— 开路径的真实关系是
  `crossings % 2 = (half(起点) + half(终点)) % 2`，RC 走法可取 1/3/5
- ❌ 旧总数 `46/23/13`、`26/22/11`
- ❌ “不相交横截线的 5-匹配延拓引理”（有 508 个反例）
- ❌ “每条走法水平步数固定”（直方图跨 17..26）

## 关键测量（Python/C++ 独立枚举，仅作设计校验，**不得作为证明引用**）

- 满分走法 **2160**，全部闭合；RC 走法 **4320**，全部闭合
- 无向环 **30**：穿越 2 次 18 条、4 次 12 条；穿越列 `(0,5)` / `(0,2,3,5)`
- 4 次穿越的 12 条：相邻配 6 / 嵌套配 6
- **60 条有向环的 `旋转 ∪ 反向` 轨道大小全部为 72**（无反射对称），`60 × 36 = 2160`
- 循环半区段数：RC `{4:2016, 2:1728, 6:576}`；RCB `{2:1296, 4:864}` —— 从不为奇，但 RC 可达 6

## 为什么定理 1 没有硬推（技术判断）

纯图论**不足以**推出闭合：存在不闭合的 36 格蛇形哈密顿路径（已构造验证）。
必须使用行+列的**计数**结构。实验定位：`R` 单独 64% 闭合、`C` 单独 64%、
`B` 单独 29%，而 **`RC` 是 4320/4320 = 100%** —— 闭合性由行+列强制，宫约束冗余。

可用的推导骨架：每个数字类的 6 格在行、列上各是双射，故该类竖步数之和为偶；
六段求和 + 端点奇偶可逼出首尾相邻。但把“双射 ⇒ 位移为零”与六段拼接在
无 mathlib 的 `Std` 环境中严格化，工作量远超本轮预算，故**诚实声明为未完成**，
未用 `axiom` 或 `sorry` 掩盖。

## 变更日志（最新在上）

- **本轮（定理 4 落地）**：新增 `Sudoku/Data30.lean`（298 行）。把 30 条无向环写成
  显式 36 格列表 `loop0`…`loop29`，经 `walkOfNodup` 装成 `W0`…`W29`，在 Lean 内
  逐条验证 `Nodup`/`adj`/`IsSudoku`/`Closed`/`crossings`；`allCross` 收集 30 个穿越数，
  `N2_eq : 18`、`N4_eq : 12` 由 `decide` 得出。全库 24 jobs 构建通过，零 sorry。
  **诚实边界**：这证明「存在 30 条，其中 18/12」，**未**证明「总共只有 30 条」，
  穷尽性仍靠 `scratch/` 外部枚举；`NOTES.md` §4 已按此改写。
  附带发现：核心库**没有** `Decidable (IsSudoku w)` 与 `Decidable (Closed w)`，
  需自建 `instance`（`Data30.lean` 顶部），`Data30` 单模块编译约 50 s。
- **本轮（补证定理 3 并核对文档）**：发现 `Crossing.lean` 中**并不存在**
  `crossingsCyclic` / `crossingsCyclic_even` / `halfSeq_period` / `crossingsCyclic_eq`，
  而 `NOTES.md` 却声称其“完全形式化”——已**真实补证**：新增 `crossings_mod_two`、
  `crossingsCyclic`（线性计数 + 回绕边）、`crossingsCyclic_even`（`omega` 收尾，无假设），
  以及 `halfSeq_zero` / `halfSeq_35` / `halfVal_row0` / `halfVal_row5` / `half_exists_two`。
  文档侧已把 §3 证明链条改为与代码**逐条对应**的真实引理名，删去两个不存在的引理；
  并用脚本核对 `NOTES.md` 全部 70 个反引号标识符均在代码中存在（`MISSING: none`）。
  定理 1 的 `two_le_length_filter` 尝试因核心库缺 `List.mem_erase` 受阻，未写入。
- **本轮（补完定理 2 群作用）**：证明 **`rotate_isSudoku` / `reverse_isSudoku`**，
  群作用真正落到**闭合数独走法**上。枢纽引理 `countAtPos_comp`（`CountAt` 对
  `Fin 36` 下标置换不变）放在 `CountLemmas.lean`，并自行归纳证出核心库缺失的
  `nodup_map` 与 `perm_map_finRange`——不依赖 `List.Nodup.map`。数字重标号方向已
  修正为 `d ↦ (d+k) mod 6`（旋转）与 `d ↦ (5-d) mod 6`（反向）。`Orbit.lean` 增
  `revIdx_surjective`。`lake build` 22 jobs 全绿，`grep` 确认零 `sorry`/`axiom`/`native_decide`。
- **上轮修正**：定理 2 状态由“完全形式化”降级为“结构已证”——旋转/反向
  会重标号数字，`IsSudoku` 不变性未证，`Count.lean` 与 `NOTES.md` 已同步声明。
- **本轮**：`Orbit.lean` 增 `reversePos_involutive`、`reversePos_ne_self`；
  `Count.lean` 重写为**零 sorry** 的打包接口（删除旧 `rotatePos_adj … sorry` 占位）；
  `Sudoku.lean` 汇总全部 9 模块；删除 `_probe.lean`；新增 `NOTES.md`（201 行）；
  `lake build` 22 jobs 全绿；`grep` 确认无 `sorry`/`axiom`/`native_decide`。
- 上轮：`Crossing.lean` 加 `crossingsCyclic`、`halfSeq_period`、`crossingsCyclic_even`。
- 上轮：`Closure.lean` 删除 `axiom walk_closed_of_rowcol`，改为诚实的假设层。
- 上轮：`Orbit.lean` 建立反转作用 + 旋转作用代数。
- 首轮：`Defs.lean` 骨架。

## 若要继续（下一轮起点）

1. 定理 4：把 30 条环具象为 30 个显式 `Walk` 项，逐个 `decide` 验证 `crossingsCyclic`，
   求和得 `{2:18, 4:12}`。属“≤30 个已知对象”的验证，不违反禁止枚举约束。
2. 定理 5：在定理 4 的对象列表上按穿越列配对分类。
3. 定理 1：优先尝试“双射 ⇒ 位移为零”的严格化；若不成，保持诚实声明。
4. ~~证明反向保持 `IsSudoku`~~ ✅ **本轮已完成**（`reverse_isSudoku`）。

- **本轮（并行模式 + 置换矩阵 + 步进规律）**：工作模式改为「用户当并行队友」：lead
  每轮只派一题、三行式（命题+签名 / 独占文件 / 验收），派完立刻自己做主线，不等。
  - 用户交付 **`Ext_ClassInj.lean`**，lead 独立复核后并入。
  - lead 自建 **`ClassMatrix.lean`（113 行）**：证出「每个数字类是一个置换矩阵」——
    单射由 `Ext_ClassInj` 提供，**满射本轮补齐**：`fin6_avoid`（`Fin 6` 的 nodup 列表
    避开 `r` 则长度 ≤ 5，靠 `(List.finRange 6).erase r` 长度 5 +
    `List.Nodup.length_le_of_subset`）推出 `classRows_mem_all` / `classCols_mem_all`，
    即 `six_le_card_rows` / `six_le_card_cols`。这让「置换矩阵」成为**完整命题**而非半边。
  - lead 自建 **`StepMove.lean`**：`adj_row_or_col`（相邻格必同行或同列）、
    `step_row_or_col`（每步保持一个坐标）、`class_parity`（同一数字类奇偶性相同），
    以及**关键动力学引理** `adj_row_cols` / `adj_col_rows` / **`horiz_no_uturn`**
    （同一行的一串步不能掉头，否则立刻回到刚离开的格，违反单射）。
  - 本轮 `lake build` 30 jobs 通过，`grep` 无 `sorry/axiom/native_decide`。
  - 顺带确认两件事：`by_contra` 在本工具链**不可用**（`unknown tactic`），须用
    `by_cases` + `absurd`；`<;> [t1; t2]` 分支语法不可用，须写 `· left; exact ...`。
  - **任务 2、任务 3 均由 lead 自己先证出**，故未派给用户；改派真正未解的**任务 4**
    （`Ext_Orbit2160.lean`：30×36 旋转轨迹两两不同 + 反向 ×2 = 2160）。

- **本轮续（`RowCells` 落地，定理 1 前置备齐）**：新增 `Sudoku/RowCells.lean`。
  - 通用鸽笼 **`fin_pigeon`**：`Fin n` 上单射自映射必满射，已并入 `ClassMatrix`。
    这让「数字类是置换矩阵」有了任意基数的一次性地基，不再逐 arity 数格子。
  - `rowCells w r` = 落在第 r 行的步号列表。**`rowCells_le_six`**（行内列号两两不同）
    与 **`rowCells_ge_six`**（6 个数字类各满射到行、`class_row_inj` 保证索引不同）夹逼，
    得 **`rowCells_six : (rowCells w r).length = 6`** —— **每行恰含 6 格**，定理 1 的关键结构事实。
  - 绕路：先试「按行求和 = 36」的 `List.sum` 路线，因核心库无
    `List.length_filter_add_length_filter_not`、`sum ∘ map` 不愿按行分裂而放弃；
    改双向夹逼一次通过。**这个模式值得复用。**
  - 踩坑：`List.Nodup.filter` 不存在，须 `List.Nodup.sublist List.filter_sublist …`；
    `∃!` 不解析；`class_row_inj` 的 `d` 是显式参数，第二个 digit 等式方向为 `digit j = d`。
  - `lake build` 32 jobs 通过，`grep` 干净，`ls Sudoku/ | grep '^_'` 无残留。

- **本轮续 2（`Basic` / `RowCells` / `ClassMatrix` 三处加固）**
  - `Basic.lean` 新增 **`parity_last`**（第 35 步的奇偶性 = 起始 + 35 mod 2）与
    **`pos_first_ne_last`**：**首末格必然不同**。35 是奇数，最后一格与第一格异色，
    故不可能重合。这是定理 1 的第一步，也顺手排除了「原地不动」的退化走法。
  - `RowCells.lean` 新增 **`allCells`**（行主序 36 格，固定对象，非搜索空间）与
    **`allCells_mem_pos`**：**走法恰好访问全部 36 格**。证明走基数而非 36 个情形：
    像集 36 个 nodup 元素全在 36 元素全集里；若漏掉一格 x，就落进 `allCells.erase x`
    （长度 35），与 `List.Nodup.length_le_of_subset` 冲突。
  - `ClassMatrix.lean` 新增 **`class_is_permutation`**：一个数字类 = 6 格、6 个不同行、
    6 个不同列、每行每列各一 —— 即**置换矩阵**。讲稿引用的正是这个完整命题。
  - `lake build` 32 jobs 通过，`grep` 干净。
  - **重要负结果**：Python 穷举 6×6 的 RC 走法再次超时（exit 124），
    而带缓存/剪枝的 oracle 得 `RC walks 4320, open 0` —— 这从反面印证
    「必须推导，不能枚举」，也说明 2160/4320 这类数字只能当 oracle 用。

## mathlib 结论（定格，不再尝试）

**本机暂不用 mathlib，主线维持 stdlib。**

- 版本匹配成立：本地 `mathlib4` 检出为 tag `v4.36.0` =
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，`lean-toolchain` 与 `leanprover/lean4:v4.36.0` 完全一致。
  即「依赖版本层面」没有问题。
- 但**对象层从未实证拿到**：`lake exe cache get` 在本机从未成功取回任何一个 olean
  （`cache:exe` 自身能编出来，随后下载环节无产出；期间还遇到过一次
  `Qq/.git/index.lock` 残留导致的 `git exited with code 128`，已清除但下载仍为零）。
- 无 olean 时只剩源码编译，而这台机器 2 核、数学库体量约 2GB 源码，
  在数分钟的会话窗口内**不可能编完**。
- 因此结论固定为：**本机暂不用 mathlib，主线维持 stdlib（`import Std` 即可）。**
  不再起任何 `cache get` 或源码编译。
- 代价与补偿：std lib 没有 `Fintype.card` / `Finset`，本工程一律用 `List` 重写
  计数论证（见 `CountLemmas` / `ClassMatrix` / `RowCells`），已够用。

## 本轮新增（步骤 A/B/C 与边集不变量）

- `Sudoku/EdgeMask.lean`：`cycSucc`、`cellCode`、`pairIdx`、`edgeMask`、`UsesEdge`，
  以及 **`edgeMask_rot : edgeMask (rotateWalk w hc k) = edgeMask w`**（已证，非枚举：
  旋转只是把 36 条边换个次序取 `|||`，用 `List.Perm.foldl_eq'` + `ac_rfl` 推导）。
- **关键负结果**：30 个环的**访问格集合完全相同**（都遍历全部 36 格，掩码 `2^36-1`），
  所以「30 个环访问格集互不相交」是**假命题**，不可写进讲稿。
  正确的不变量是**边集掩码** `edgeMask`：30 个值互不相同。
- `Sudoku/OrbitCount.lean`：`edgeMasks`、`loopTraces`、`reflTraces`、`reflFree`。
  `lake build` 全绿，`grep sorry` 空。
## 本轮新增（步骤 D：2160 条的互异性，纯推导）

上一轮结尾写的「2160 条轨迹两两互异（已实测核对）」只是 oracle，本轮把它**证成**了。

**为什么不能用 `decide`**：对 `(loopTraces ++ reflTraces).Nodup` 直接 `decide`，
后台跑 10 分钟以上不返回（2160 条 36 元列表的互异性检查），`maxHeartbeats` 提到
2000000 仍超时。这正好印证「禁止枚举 2160 条走法」——该命题必须推导。

**推导路线**（`Sudoku/OrbitDistinct.lean`，42 jobs 全绿）：

1. `trace_rot_edgeMask`：若 `trace (rotateWalk w1 hc1 a) = trace (rotateWalk w2 hc2 b)`，
   则 `edgeMask w1 = edgeMask w2`。证明：`trace_det_edgeMask` 给出旋转后的掩码相等，
   再用 `edgeMask_rot` 把两次旋转各剥掉，得到原掩码相等。
2. `rotTraces_disjoint`：掩码不同的两个环，其 36 条轨迹**没有**交集。
   若 `t` 同属两者，由 (1) 得掩码相等，矛盾。
3. `rotTraces_nodup`（在 `EdgeMaskRev.lean`）：单个环的 36 条轨迹互异。
   两个旋转若轨迹相同，`List.map_inj_left` 反推逐点位置相等，
   再由 `rotatePos_inj_on` 得旋转下标相等 → `Fin.ext`。
4. `blocks_nodup`：一般性引理，把「两两不相交 + 各自 `Nodup`」的块汇成
   `flatten.Nodup`，归纳 + `List.nodup_append` + `List.mem_flatten`。
5. `edgeMasks_eq_map : edgeMasks = loopWalks.map edgeMask`（`rfl` 级别），
   于是 `edgeMasks_nodup` 正是「30 个环掩码互异」；`loopWalks_mask_inj` 把它变成
   「下标不同 ⇒ 掩码不同」。

**关键点**：整条链的唯一计算输入是 `edgeMasks_nodup`（30 个 `Nat` 的比较，19 s），
完全不触碰 2160。`reflFree_true`（21 s）同样只覆盖 30 × 36 个旋转下标。

`#print axioms` 审计：以上定理仅依赖 `propext` / `Classical.choice` / `Quot.sound`，
无 `sorryAx`。全库 19 个模块、2831 行、42 jobs。