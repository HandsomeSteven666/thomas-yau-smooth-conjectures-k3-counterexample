# 特征标线丛、点与有限扭曲的生成

2026 年 12 月 26 日。中文与英文证明由 Codex 撰写、逐步自审。尚未经独立同行评审。

[中文稿](analytic-generation-zh.pdf)　[English manuscript](analytic-generation-en.pdf)　[前篇 I](analytic-index-zh.pdf)　[前篇所用文献与各步复核](index-review-zh.md)

## 从整除性到生成

设 K 是复系数万有 Novikov 域，允许实指数且各实界下只有有限项。取 m ≥ 3，D 为可逆实矩阵，所有 m² 个元素有理线性无关。环面 Y 取单项式周期 T^(Dn)。本文的定理 1 与 11 断言如下。

- 每个真解析支撑都是有限集。每个正秩相干层都非零地映到某个由常数乘子定义的线丛。
- 每个自反层局部自由，具有以这类线丛为商的有限子丛过滤。所有有界相干复形由这些线丛和点的摩天楼层用有限次移位、直和与三角生成。
- 对 I 推论 11 的乘子扭曲，拉到 d 倍覆盖上时，对应生成元是有限 Heisenberg 群的轨道点层和 P ⊗ V，V 是给定本原中心特征标下的 d^m 维不可约表示，P 是带普通线性化的特征标线丛。该结论也适用于合数 d。

此处没有采用任何 Fukaya 范畴的稳定性、生成性或特殊拉格朗日代表存在性。用于 Thomas–Yau–Joyce 时，必须另证所取比较函子在所讨论对象范围内全忠实、两类生成元确有几何原像，并核准相位和中心荷。无盘嵌入对象上的结论也不能自动推广到带任意边界上链的浸入对象。

## 关键风险和复核

1. **只假设 D 的项独立。** 热带闭链的整数张量 W 把整切向量格与周期格分开。正性先证明 W 非零。混合外乘与内乘的关系只含 D 的一次项。对每个非零候选系数可以选中唯一贡献的输出位置。不能用二阶子式独立作隐藏的更强假设。另给形式闭包及 Hodge 类的第二个证明。
2. **热带边界。** 对紧多重环域的闭解析子空间只在赋值盒内部使用平衡性。边界的像不必平衡。核对 Gubler [math/0609383v2](https://arxiv.org/abs/math/0609383v2) 定理 5.6 和 Gubler–Jell–Rabinoff [2111.05741v3](https://arxiv.org/abs/2111.05741v3) 定理 9.7。形式闭包的维数用 [1508.01179v2](https://arxiv.org/abs/1508.01179v2) 命题 2.7(3)。
3. **截断相容性。** I 的秩证法可以每阶另选映射。这里若也这样做就无法抽取所需的单一参数。先固定有限表示、关系模生成元的提升及粘合证据，再取全部系数指数所生成的局部有限幺半群。用紧复空间的收敛完备形变和带既定同构的形式提升性质，逐阶提升源，输运目标态射和对合的图形。参考 Grauert [原作书目](https://doi.org/10.1007/BF01390171) 及 Buchweitz–Flenner [math/9912245v1](https://arxiv.org/abs/math/9912245v1) §6.5、§7.18。只需给定一列相容选择，不用通用性或唯一性。无需把 Novikov 级数当作复收敛级数。
4. **全参数族。** 两侧的锥扇同步选取。乘积图的射线成对出现在同一基底射线上方。利用单项式因子的阶和自由格作用定义除子模，交叠局部化一致。边界可能只有相干层。平方零空间、对合及相干延拓都不要求特殊纤维光滑。
5. **保留非消失参数。** 用最高次直像的支撑，先在稠密的复环面纤维上借 Meinhardt 的复数论证和 Serre 对偶证明非空，再用固有性。最高次直像对有限 Artin 测试的换基用右正合性逐项证明，另核 [2406.09879v1](https://arxiv.org/abs/2406.09879v1) 引理 2.13。一般次数没有采用这种无平坦性换基。
6. **解析提升。** 采用 Hironaka 的固有全纯映射平坦化定理 [1975](https://doi.org/10.2307/2373721)。本次查到原作书目信息，并在 Barlet 与 Magnússon [2305.13005](https://arxiv.org/abs/2305.13005) 第 5 页及 Rydh [2501.08394](https://arxiv.org/abs/2501.08394) 导言对照其固有情形。未声称逐页复核 1975 年原文。每次爆破使用像赋值最小的中心生成元。后来的局部同态可能不单射，故用原基底上的非零函数防止落入中心。平坦化后切出有限满局部芽，再用整性和 K 代数闭将提升落在原赋值环。代数闭性见 [0802.1703v3](https://arxiv.org/abs/0802.1703v3) 引理 14.1。
7. **从复数转回赋值域。** 对有限 Artin 代数上的加厚用 [SGA 1](https://arxiv.org/abs/math/0206203v2) 第 XII 讲命题 3.2(v)、推论 4.3。仅需代数加厚的固有性，不假设退化族射影。再张量 R/(T^N) 时以任意秩自由呈示及有限仿射覆盖检验最高次上同调，不假设这个换基平坦。
8. **防止截断伪非消失。** 每阶得到整个 R/(T^N) 作为商，而非仅仅非零。若泛纤维最高次上同调消失，Banach 开映射定理给出原像的一致范数估计，强制所有截断均被同一个 T^a 零化。形式模可能有挠，另外对有限呈示使用闭像和开映射处理。刚性 Serre 对偶采用 Beyer、van der Put 的定理，另查 [2606.10057v3](https://arxiv.org/abs/2606.10057v3) 和 [2209.08732v4](https://arxiv.org/abs/2209.08732v4) 备注 24.8 的适用范围。
9. **从映射到过滤。** 非零线丛映射先给出一般点处单射。要保证商自反，必须用 m ≥ 3 的深度不等式及例外集有限。扭曲时用 Hom 子空间的求值，逐层证明给出子丛，保证商仍可归纳。没有把秩整除当作生成性。

## 检索与复算

[arXiv 检索式及回收数](checks/generation-arxiv-queries.tsv)　[预印本题录](checks/generation-arxiv.tsv)　[GitHub 结果](checks/generation-github.tsv)

本轮附加 14 组 arXiv 请求，去重 207 条记录。GitHub 66 组查询，去重 277 条可见链接。范围含 OpenAI、Anthropic、Google Research、Google DeepMind，并含不限组织的检索。只按题录、文件和有关段落核验相关结果，不主张覆盖全部平台、未公开材料或每项全文。例见 OpenAI 的[平坦化段落](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Orbifold-and-logarithmic-Iitaka-subadditivity-September-26-2026/build/sections/models.tex)、[正流下降段落](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Numerical-semiampleness-of-nef-adjoint-classes-on-compact-Kahler-manifolds-October-6-2026/build/sections/03-descent.tex)，Google DeepMind 的[仿射热带化](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/AlgebraicGeometry/Tropical/AffineToric.lean)及[热带概形](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/AlgebraicGeometry/Tropical/Scheme.lean)。这些材料没有被用作上述新结论的证明依据。检索不到同一结论不构成首创性证明。

[可复算脚本](checks/generation-check.py) 枚举维数 2 至 8 的各混合算子的基位置，另在维数 2 至 5 检查交错符号，随机取整数矩阵核算转置格作用、因子上闭链和乘积图的最小值公式。[运行记录](checks/generation-verification.txt) 是有限算术检验，不能验证解析论证。

在 source 目录中分别以 XeLaTeX 编译 analytic-generation-zh.tex 与 analytic-generation-en.tex，使用多次编译更新引用。依赖前篇 I 的部分详见正文 §1.1 及 §3。
