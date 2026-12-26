# 平坦 Calabi–Yau 环面上的稳定性与特殊代表

2026 年 12 月 26 日 · 中英文研究稿及自审 · 尚未经独立同行评审

[中文稿](torus-stability-zh.pdf) · [English manuscript](torus-stability-en.pdf) · [源码](source/slicing/) · [所用解析生成定理及复核](generation-review-zh.md) · [紧致流的收敛及复核](flow-review-zh.md)

## 结果的范围

1. 定理 3 对一般三角范畴给出两因子判据。事先给定候选特殊对象，要求在取直和项后生成、相位下降方向的零次态射消失、荷的模控制格范数。要得到以这些对象的同相位扩张作为全部半稳定对象的 Bridgeland 稳定性条件，充要条件是每个指定方向的非零一次扩张都能用总代价严格较小的候选对象序列表示。这里只要求某个三角过滤，无须它已经按相位排序。任意手术降体积尚不能保证这种表示。
2. 定理 1 处理复维 m ≥ 3、具有两个横截拉格朗日子环面 A、B、其整基间辛配对的 m² 个数在有理数域上线性无关的平坦环面。交点数可任意。取满足无圆盘条件的嵌入带分次自旋膜、秩一赋值零的 Novikov 局部系统和有限三角扭曲复形。两族平移生成整个**这一范畴**，不用再抽取直和项。用两族的相位和周期确定唯一稳定性条件。
3. 若正角之和在 π 至 (m−1)π 之间，包含端点，则在这个范畴内验证 [Joyce 3.2(a)、(b) 和 (c)′](https://arxiv.org/pdf/1401.4949v2#page=24)，以及 (c) 的存在性和备注 3.3(ii) 的积分流唯一性。相位窗口刻画还给出 [3.5](https://arxiv.org/pdf/1401.4949v2#page=26)，幂等完备给出 3.6 的相应结论。三角数据按备注 2.24 在不交并浸入上实施。没有证明 Joyce 期望的最大扩充等价于此范畴，尤其尚未吸收任意含换支的边界上链。未断言覆盖参数化和数据选择唯一。
4. 正交时，定理 2 的最小体积和命题 14 至 16 的极限重数及相位间隙结论同时适用。维数至少四时从指定几乎校准嵌入膜出发的长时光滑嵌入流必光滑收敛到单重平移环面。这里用到 [CF 的定理 2 及推论 13](compact-flow-zh.pdf)。没有由此推出长时存在性。三维时相位间隙较小，不能据此排除混合对象。

## 逐步核查

| 环节 | 容易误用的推论 | 稿中使用的依据 |
| --- | --- | --- |
| 定理 3 | 仅由非分裂推断质量严格下降 | 必须检验相位次序。让 U 和 V[1] 同入开窗口，在旋转的心中对连接映射的像计数。积分恢复质量。逆向用格范数及正荷界取最小代价，再取最少逆序数。 |
| 引理 4 | 预设所求的心已经存在 | 对移位的序列交换和删除，构造截断三角。幂等分裂用上同调幅度归纳。再用已得出的有界心处理直和项。 |
| 引理 5、命题 6 | 反转 Floer 次数，或把有理张成当成整生成 | 固定 Joyce 式 (2.13) 的约定，A 到 B 次数零，反向 m。先由逐项收缩及 Euler 配对得到有理坐标。整坐标由命题 11 给出。 |
| 引理 7 | 对不满足圆盘条件的对象直接援引现成比较，或省略局部系统 | 明用 [Abouzaid 1408.6794v2](https://arxiv.org/abs/1408.6794v2) 式 (2.50)、定理 2.10、命题 8.8、附录 A 及 [1703.07898v2](https://arxiv.org/abs/1703.07898v2) 定理 1.1、推论 1.2。额外的秩一系数逐弧插入，检查胶合、环带、收敛、带过滤的局部对偶和消解。这个系数扩展由稿中论证承担。 |
| 引理 8、命题 9 | 以一般点的秩推断点层、漏掉非常值单位、或在扩大对象集时暗用统一函子 | 用导出纤维和负次自态射消失判定点层。用路径矩形通量及截面特征标实现全部常数乘子。只需每一有限组上的比较，扩大时在公共细分上用 [1404.2659v1](https://arxiv.org/abs/1404.2659v1) 命题 3.11、3.12 及推论 3.13 等的局部同伦比较上同调层。 |
| 引理 10、命题 11 | 把覆盖上的生成直接套到商空间 | 各多边形固定输出后唯一提升。两族简单对象的轨道无稳定子，由此取最低次上同调中的轨道直和单射，下降态射并逐步减小总长度。 |
| 命题 12、§7 | 在边界误删同相位的非零扩张，或仅由荷判断代表唯一 | 相位严格下降时才删除可逆连接。保留同相位块。最高、最低相位用非零态射探测。用局部 Laplace 扰动排除不同子流形的零次态射，最后用 Jordan–Hölder 确定带重数的积分流。 |
| 引理 13 至命题 15 | 将 Euler 数当成逐次上同调，或丢掉相邻移位抵消 | 避开有限多个平移探测，按过滤顺序使每个可能的连接映射靶消失。投影的逐次 Jacobian 权重连续。由上链维数减去上同调维数，向下递推微分秩。极限额外项只能成对出现。 |
| 命题 16、流 | 仅凭弱收敛升级为光滑收敛 | 先以端点严格不等式和自态射环控制标签数，再以探测和 Hausdorff 收敛定位，最后在平坦覆盖上检验固定尺度高斯密度，使用 White 局部正则性。 |

## 文献和可复算数据

[14 组 arXiv 查询](checks/slicing-arxiv-queries.tsv) · [224 条去重题录](checks/slicing-arxiv.tsv) · [66 组 GitHub 检索，372 个不同可见链接](checks/slicing-github.tsv)

进一步对照了 [Wu 的等变分裂生成](https://arxiv.org/abs/1501.06257v1)、[Muñiz-Brea 的环面 Fourier 变换](https://arxiv.org/abs/2411.16543v2)、[双椭圆曲面的 K 理论](https://arxiv.org/abs/2403.17098v1)、[Chan–Suen](https://arxiv.org/abs/1712.02586v2)、[Kobayashi](https://arxiv.org/abs/1905.00692v3)、[Imagi 的唯一性](https://arxiv.org/abs/2012.14647v2)、[Li 的定量唯一性](https://arxiv.org/abs/2207.08047v1)。[Kapota–Solomon](https://arxiv.org/abs/2611.17282v1) 的定理 1.12 使用文中列出的猜想与生成前提。[Piccirilli](https://arxiv.org/abs/2612.38119v1) 讨论分次量子上同调和相关膜的结构。这里均未将其用作一般稳定性存在定理。

GitHub 查到的相邻材料包括 OpenAI 的[超 Kähler 强 SYZ 猜想稿导言](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Strong-Hyperkahler-SYZ-Conjecture-September-23-2026/build/sections/introduction.tex)及[构造段落](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Strong-Hyperkahler-SYZ-Conjecture-September-23-2026/build/sections/completion.tex)、Google DeepMind 的[变分簇度量](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/MeasureTheory/Geometric/VarifoldMetric.lean)及 [Novikov 级数剩余](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/RingTheory/NovikovSeries/Residue.lean) 文件。检索还含 Anthropic、Google Research 等限定查询及不限组织的查询。仅按有关题录、文件及段落核验，未发现可以直接取代本论证的一般结果。未假设机构名称、收录或题名等价于已核验的证明，亦不声称穷尽或首创。

[检验代码](checks/slicing-check.py) 对 m = 3 至 9，含两个边界，复算移位公式、相邻微分秩、投影不等式和通量乘子。见[运行输出](checks/slicing-verification.txt)。这只检验有限算术实例。中英文主文件在 source 内用 XeLaTeX 编译多遍以更新引用。
