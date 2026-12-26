# 分次拉格朗日浸入与特殊拉格朗日分解的整同调障碍

2026 年 12 月 26 日 · 研究手稿与自审 · 尚未经独立同行评审

[中文稿](primitive-classes-zh.pdf) · [English manuscript](primitive-classes-en.pdf) · [分节 TeX](source/classes/) · [整数外代数复算](checks/classes-check.py)

## 结论和边界

定理 1 在一般紧 Calabi–Yau 上给出有理像，在环面和复维数至多三时给出完整整数像，复维四时还需自旋代表和整除条件。这里的问题是能否以带分次、自旋的闭拉格朗日**浸入**代表给定类。允许不连通，没有给定正则同伦类或哈密顿同位类的约束。

定理 2 对所有 $m\ge3$ 与 $d\ge2$ 构造紧平坦 Calabi–Yau 环面。特殊拉格朗日积分闭链生成的子群在上述浸入类群中指数恰为 $d$。$m=3,d=2$ 时本原类 $([A]+[B])/2$ 的两个整交数绝对值都是 $4$，而特殊拉格朗日闭链的任何整数和与 $A,B$ 的交数都被 $8$ 整除。命题 12 还排除了任意相位精度版本。推论 13 排除所有光滑段间只作保类不增体积的局部有限次替换而全时存在的方案。

**未解决的范畴问题**　[Joyce 3.2(a)、(c)、(c)′](https://arxiv.org/pdf/1401.4949v2#page=24) 组合起来对保留整数基本类的扩充施加命题 14 的必要条件。即使潜在反例从未半稳定，也能向它的全部有限 Harder–Narasimhan 因子应用此条件。然而 [Joyce 第 23 页](https://arxiv.org/pdf/1401.4949v2#page=23) 明确要求有边界上链。未证明这些剩余类有无阻碍对象，故尚无紧致范畴猜想反例。也不能用拟议的稳定条件倒推所有这些类有阻碍。两者均需独立的 Floer 理论论证。

## 逐项检查

| 位置 | 失效风险 | 核对方法 |
| --- | --- | --- |
| 引理 3 | 稳定丛同构未必给同秩同构。相位也可能有绕数 | $B\mathrm{SU}(a)\to B\mathrm{SU}(a+1)$ 的纤维是 $S^{2a+1}$，足以在 $m$ 维底上消去稳定化。先用保行列式同构取得常相位形式微分，再按 [Rathel-Fournier 定理 2.3](https://arxiv.org/pdf/2409.14651v1#page=5) 的拉格朗日丛单射同伦输运分次。只需普通同调像，不把原文的定向配边群等同于这里带分次的群。 |
| 引理 4、命题 5 | 有理满射只会实现某个倍数 | 加入辛类拉回零伦这一层的同伦余纤维对每个素数都模素数无同调。用有下界谱的 Hurewicz 定理推出其同伦群唯一可除。故这一层无有限阶障碍。先前的自旋与特殊酉切丛问题仍在整数群中处理。 |
| 引理 6、推论 7 | 把实辛形式当有理类，或遗漏高次关系 | 按有理无关系数展开，同时消去各分量。模型的两次拉回在单连通底上，利用 Kähler 形式性及自由偶生成元。只在 $m\le6$ 用次数排除原像里同时有 $y$ 和 $e$ 的项。 |
| 命题 8 | 有理手术可能保不住本原类 | 用整数自由群的本原核基元作纽结手术。外部的子午线由对偶曲面杀掉，沿二柄迹延拓映射。此证明对三维直接实现本原类，独立于谱的提升。 |
| 引理 9 | 两个子环面张成格可能已饱和 | 在 $u_i,h_i$ 整基展开 $v_i=d h_i-u_i$。最小的非纯 $u$ 系数绝对值为 $d$。只需矩阵各项有理线性无关，无须代数独立。 |
| 引理 10、11 | 只排除了光滑不可约代表 | 主角取等条件逐点迫使切平面为两种之一，边界方程在两组外代数因子上分开。平移不变性和正整数密度强迫有限多个整重陪集。不要求奇异点孤立。$m=2$ 的取等条件不同。 |
| 命题 12、推论 13 | 弱极限失去同调或只适用于固定拓扑 | 环面同调无扭，有限个整周期测试即可。窄带切割的填充在相邻带相消，体积上界固定，允许拓扑变化。 |
| 命题 14 | 试图把基本类约束自动提升到 Fukaya 范畴 | [Akaho–Joyce 命题 13.9](https://arxiv.org/pdf/0803.0717v1#page=86) 的一组充分条件不成立，不能由此断定有阻碍或无阻碍。特别是有一次换支的圆盘的提升不是源中的闭路。 |

## 本轮增补检索

[arXiv 查询](checks/classes-arxiv-queries.tsv) 记录 27 组，13 组返回有效元数据，其中一组只取前 65 条。另 14 组遭遇限流或超时，表内的 unavailable 不表示零命中。[去重清单](checks/classes-arxiv.tsv) 有 240 个版本号条目，按题名和摘要筛选，集中核对用于证明的原文。早先各轮的猜想名、机构、预印本和 GitHub 交叉检索另有独立清单。检索不构成优先权或完整性的证明。

- [Rathel-Fournier](https://arxiv.org/abs/2409.14651v1) 已给出定向拉格朗日浸入配边的 Thom 谱框架。本文在其中分出整数提升问题，计算自旋分次普通同调像。
- [Hotchkiss](https://arxiv.org/abs/2301.09293v1) 在复环面语境下的扭曲层指数结果提示了一种镜像解释。要用到本题，仍须证明相应非阿基米德结论及比较函子，本文不借用这一推测。
- [GitHub 文件检索](checks/classes-github.tsv) 75 组查询，201 个不同的可见文件链接，包含机构限定词。核对了 OpenAI 关于[余切丛内生成族](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-counterexample-to-the-nearby-Lagrangian-conjecture-September-23-2026/build/sections/embedding.tex)和[四维共同拉格朗日局部变形](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Deforming-hypersymplectic-four-manifolds-to-hyperkahler-triples-October-7-2026/build/sections/07-pencil.tex)的段落，以及 Google DeepMind 的[度量近似](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2412.19778/README.md)和[拉格朗日对应](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2301.04143/README.md)条目。未从这些材料及 Anthropic 限定检索中发现本题一般解答。无命中不表示不存在未索引材料。

## 复算

在项目根目录运行 python3 checks/classes-check.py 可复算 48 组整格和交数、六组混合收缩及查询记录一致性。预期见[复算输出](checks/classes-verification.txt)。这些是检查公式和录入的有限样本，证明在正文。在 source 目录用 XeLaTeX 分别编译 primitive-classes-zh.tex 和 primitive-classes-en.tex 三次。
