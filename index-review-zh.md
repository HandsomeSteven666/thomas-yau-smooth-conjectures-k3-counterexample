# Novikov 域解析环面的相干指数及其对族 Floer 理论的约束

2026 年 12 月 26 日 · 研究稿及自审 · 尚未经独立同行评审

[中文稿](analytic-index-zh.pdf) · [English manuscript](analytic-index-en.pdf) · [分节 TeX](source/index/) · [上一篇整同调稿](primitive-classes-zh.pdf)

## 结论

- 定理 1 与推论 11 处理复系数万有 Novikov 域上维数 $m\ge3$ 的特定解析环面。周期为单项式，赋值矩阵的 $m^2$ 项在有理数域上线性无关。对所写乘子，所有扭曲相干层的泛秩都被 $d^m$ 整除。有限 Heisenberg 群的标准表示使此界可达。
- 定理 12 把这个约束传回前一稿的紧平坦环面。闭定向自旋分次嵌入拉格朗日若对某个驯服殆复结构不围非常值全纯圆盘，则与两个方向纤维的交数均被 $d^m$ 整除。由此它的基本类必在特殊拉格朗日积分闭链生成的子群内。这个必要条件不使用环境稳定条件，也不使用 Joyce 猜想。
- 例如 $m=3,d=2$ 时，前一稿的本原浸入类的两个交数绝对值都是 $4$。带指定扭曲和交错秩的两个解析族只要有一个存在，就会要求相应交数被 $8$ 整除。因此这样的解析族排除了该候选。没有据此推断任意带边界上链的浸入都有这些族。

## 证明审查

| 环节 | 关键风险 | 处理 |
| --- | --- | --- |
| 引理 2 | 只在向量丛上证整除，无法用于完美复形上同调 | 取双对偶，最小正秩饱和子层自反稳定。在复环面上用 [Meinhardt 命题 2.4](https://arxiv.org/abs/0708.3053v2) 所用的 Bando–Siu 结论。线丛平移提升交换且可正规化，求值映射的泛秩由亚纯函数为常数保证，故能对余核归纳。 |
| 引理 3 | 非极化实周期很难给多个变动参数选整面 | 先把矩阵也视为变量，使平移成为整线性剪切。逐单形插值保第一坐标。固定矩阵后用压缩映射证双射。避免有限多个有理投影壁后，锥的射线才只落在参数坐标射线上。 |
| 命题 4 | 无穷扇取商未必适当 | 只需在基参数的非零方向局部有限。最小奇异值下界和正负单项式给出紧集间平移数有限。有限多组有界单项式图覆盖商中稠密开部，紧闭性补齐边界。 |
| 命题 5 | 复解析族与形式模型不一定是同一退化 | 直接给出同一幺半群代数，逐指数有一个参数自由基元。基变换到幂零参数时，不覆盖整个参数象限的交为空。其余面粘合按同一组单项式进行。未假定存在射影紧化或整个解析族代数化。 |
| 引理 6 | 格可能失去群作用或泛秩 | 在全体群平移的直和中取等变对角副本的饱和格。使用 [Li 第 4 节](https://arxiv.org/pdf/1704.03109v2#page=5) 的形式格步骤和 [António–Porta 定理 3.23](https://arxiv.org/abs/1906.07044v1) 所涉模型存在性，不用 Li 要求射影约化的主定理。借助平坦性在中心纤维的乘积图中读出秩。 |
| 引理 7 | $R/(T^E)$ 对小 Artin 子代数未必平坦 | 逐个提升余域上一组有限的关系模生成元后再扩大子代数，检查 Tor 消失。依赖 Novikov 指数在每个上界下有限的性质，未推广到一般 Hahn 级数域。 |
| 命题 8 | 中心纤维奇异，层也可能非局部自由 | 取平方零加厚的有限映射，使用 [Buchweitz–Flenner 第 7.18 节，特别是第 55 页](https://arxiv.org/pdf/math/9912245v1#page=55) 所述映射收敛变形，按相对 Douady 图像芽加入有限群和关系。用中心特征直和因子取回层。变形中的代数不再平方零也无妨。 |
| 引理 9、10 | 不同截断未必给相容的解析弧。代数无关系也不等于解析映射满秩 | 只需逐阶局部环同态。绕数不满秩会给出正规化上的单项式单位，整关系有唯一最低权项。各坏分支相乘再取幂仍保持此性质，不能在高截断消失。有了满秩绕数，用对数的解析延拓排除每条多项式关系，再用 Baire 定理。 |
| 推论 11 | 交换子的符号或指数可能相差一个 $d$ | 先在乘法群上取 $z=w^d$ 再乘单项式，最后按 $d\mathbb Z^m$ 下降。比较 [Abouzaid 式 (2.38)–(2.40)、定义 2.7 及注 2.8](https://arxiv.org/pdf/1408.6794v2#page=10)。所用层取逆扭曲，两种本原中心特征均有相同整除性。 |
| 定理 12 | 将嵌入且无圆盘的结论越界用于带换支浸入，或错误要求逐点上同调与特化交换 | 所用 [Abouzaid 定理 2.10](https://arxiv.org/pdf/1408.6794v2#page=13) 明列条件 (2.50)。用局部有限自由复形的交错秩。对更一般对象将族存在性和交错秩作为独立输入。 |

## 文献和核验记录

- [Hotchkiss 定理 4.1](https://arxiv.org/pdf/2301.09293v1#page=6) 给出一般复环面上的相干指数。本文所需的是跨域步骤。[Hotchkiss–Perry](https://arxiv.org/abs/2405.03315v2) 的周期指数上界涉及代数阿贝尔三维簇。[Ruoxi Li](https://arxiv.org/abs/2605.30530v2) 研究阿贝尔簇的平凡化同源和半齐性丛。[Belmans–Hotchkiss](https://arxiv.org/abs/2608.09436v1) 研究加强的超 Kähler 指数猜想。[Heuer–Mann–Werner](https://arxiv.org/abs/2107.09403v2) 在扩张 $p$ 进数域的底域上工作。这些假设不能互换。特别是这里非零整矩阵 $M$ 不可能使 $M^\mathsf{T}D$ 对称，因为比较两个不同列的系数即迫使相关列全为零。
- 本轮[16 组 arXiv 查询](checks/index-arxiv-queries.tsv) 有 15 组取得元数据，另有一组限流或超时。[去重表](checks/index-arxiv.tsv) 为 208 个带版本号的条目。检索条目按相关性筛选，未将所有题名命中视为已核全文。
- [GitHub 检索](checks/index-github.tsv) 66 组查询、206 个不同可见链接。抽查了 OpenAI 的[相对模问题相关段落](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Log-abundance-for-compact-Kahler-spaces-under-logarithmic-Iitaka-subadditivity-October-6-2026/build/sections/07-signed-rigidity.tex)和[正特征 Tate 手稿](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex)。Google DeepMind 的一个 period-index 词面命中实为[度量概周期性形式化](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2209.13576/README.md)。连同 Anthropic 等限定查询，未发现可直接代替本论证的机构手稿。这不是文献穷尽或首创性声明。
- [算术检查代码](checks/index-check.py) 在复维 3 至 6、$d=2,\ldots,7$ 复算有限 Heisenberg 群、乘子的符号和整指数，预期见[运行输出](checks/index-verification.txt)。有限计算只检查公式，不能验证解析定理。中英文稿分别在 source 目录用 XeLaTeX 编译 analytic-index-zh.tex 与 analytic-index-en.tex。
