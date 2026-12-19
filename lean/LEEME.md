# Verificación formal de los umbrales de Zarankiewicz

**Bernardo Quintero** · 19 de diciembre de 2026 · [Artículo](../thresholds.pdf) · [Suplemento matemático](supplement.pdf) · [Índice de los teoremas de Lean](README.md)

## Cómo leer los enunciados

El comando `lake env lean Statements.lean` imprime los enunciados en el orden del artículo. El [índice](Statements.lean) remite a cinco ficheros que facilitan la comparación con el texto.

* [Teoremas 1–3](Thresholds/PaperMain.lean) con cuantificadores expandidos, producto de grados y las dos orientaciones en el caso ordinario.
* [Corolario 4](Thresholds/PaperApplications.lean) con testigos uniformes, mínimo de Ramsey diagonal, imágenes de copias, máximo de cliques y cotas para el número de Ramsey mixto.
* [Lemas 5–6 y teorema 12](Thresholds/PaperGeometry.lean) con dimensión de Krull exacta y primos mínimos sobre la clausura algebraica.
* [Corolario 7](Thresholds/PaperPartite.lean) con las inyecciones de las partes prescritas.
* [Lemas 9–10](Thresholds/PaperFlags.lean) con las formas ponderadas, todas las longitudes positivas y un umbral explícito para la probabilidad y el tamaño del conjunto retenido.

## Qué se ha demostrado

* **Teorema 1.** [Prueba matricial](Thresholds/SidedUniform.lean) y [máximo con las clases prescritas](Thresholds/SidedNumber.lean). Se elige un único umbral para todos los parámetros del enunciado. Para $q\ge2^{40}$, bajo las condiciones de la sección 11 del suplemento, la construcción finita controla simultáneamente todos los patrones de colores sobre cada lista de $s$ filas distintas.
* **Teorema 2.** [Número extremal ordinario](Thresholds/Ordinary.lean) con la definición de Mathlib. Lean demuestra la cota inferior, la suficiencia eventual de $4{,}571^s$ y la optimalidad del exponente para $s,t$ fijos en el rango del teorema mediante la [cota superior de Kővári, Sós y Turán](Thresholds/KST.lean).
* **Teorema 3.** [Coloración de todos los conjuntos de tamaño $d$](Thresholds/ColourTheorem.lean). Para cada $d$ fijo y todas las potencias de primo suficientemente grandes, el error relativo del número de vértices es a lo sumo $2/\sqrt q$ uniformemente para todo $S\ge2$. La prueba incluye los dos regímenes excepcionales y la cota $C_2=84$.
* **Corolario 4(1).** Las cotas inferiores se expresan mediante testigos. [Cotas extremal y diagonal](Thresholds/AppExtremal.lean) con las constantes principales y [cota superior para grafos](Thresholds/AppRamsey.lean). La exclusión cubre simultáneamente todas las bases con $S$ aristas.
* **Corolario 4(2).** Se cuentan [imágenes distintas, incluidos los vértices aislados](Thresholds/AppCopies.lean). Se demuestra el [orden exacto del número de cliques](Thresholds/AppCliqueBounds.lean) para $2\le m\le s+1$.
* **Corolario 4(3).** [Número de Ramsey no diagonal](Thresholds/OffRamsey.lean) como mínimo que fuerza una copia en alguno de los $K+1$ colores. Lean comprueba el orden $(n/\log n)^s$ para $K\ge3$, $s\ge2$ y $t>L_2(s)$. La [cota inferior](Thresholds/OffLower.lean) trata todo el intervalo mediante el momento de orden 16. La [cota superior](Thresholds/HardBound.lean) utiliza conjuntos independientes ponderados. El caso con un único color total da exactamente $n$.
* **Ampliación de la sección 15 del suplemento.** El mismo $t>L_d(S)$ garantiza la [cota inferior para cada patrón fijo](Thresholds/AppCounting.lean) con hasta $E(d,S)$ aristas. [Se prueba](Thresholds/AppConsequences.lean) que $E\ge4S^2$ y que $E(2,s)/s^2\to143/16$. Para cliques la cota inferior cubre $m\le2s$. Fuera del intervalo anterior no se afirma una cota superior coincidente.
* **Corolario 7.** Se prueba la [exclusión de copias que respeten las partes](Thresholds/SidedLocalBounds.lean) para cualquier base dada. Al fijar una arista, basta $\prod_i v_i^{u_i-1}\le n^{aS}$ para partes de la base de tamaños $u_i$ y partes del anfitrión de tamaños $v_i$. El artículo usaba los exponentes $u_i$. Se garantiza el grado de cada tupla transversal hacia la última parte.
* **Ampliación de las secciones 19 y 20 del suplemento.** Un [lema local](Thresholds/LocalLemma.lean) permite controlar familias de listas de filas según el número de listas que pasan por una fila en una posición dada. La [cota para cada fila](Thresholds/LocalDensity.lean) permite densidades distintas. Para matrices basta $m^{s-1}\le n^{as}$ con el mismo umbral.
* **Recuento de patrones mayores.** Para $S\ge800d$, la [prueba con presupuesto arbitrario](Thresholds/FlexCounting.lean) da un umbral explícito para cualquier número de aristas. Si $E(S)/S^3\to c$, la [prueba asintótica](Thresholds/CubicCounting.lean) admite cualquier base estrictamente superior a $\Lambda\,2^{6\sqrt{6c}}$. En particular, $t\ge8^S$ basta para $384e\le S^3$ y $S$ suficientemente grande a $d$ fijo. Se fija el patrón antes de tomar el límite en $n$.
* **Transición completa con clases intermedias iguales.** El [teorema uniforme](Thresholds/WindowTheorem.lean) cubre $1\le b<s<a$ y todos los enteros $s\le t\le n$. En particular, para $K^{(3)}_{1,2,3}$ frente a $K^{(3)}_{2,2,t}$, la [prueba explícita](Checks.lean) da como término principal $n^5\max\{1,(t/n^{1/3})^{3/2}\}/12$. El resultado incluye grafos ordinarios. Las secciones 37 a 40 explican la [separación por grados](Thresholds/WindowUpper.lean).
* **Primera transición.** La [cota inferior](Thresholds/MultiCentres.lean) elige entre dos construcciones. La [cota superior](Thresholds/MultiTransition.lean) usa los grados enteros de las extensiones y da la constante exacta por debajo de la escala crítica. Para $K^{(3)}_{1,2,3}$ frente a $K^{(3)}_{2,2,t}$ resulta $n^5/12$ en primer orden para $2\le t=o(n^{1/3})$. Las secciones 34 a 36 explican el alcance de la estimación en la transición.
* **Constante principal.** En el régimen de la sección 25 se prueba el [mismo coeficiente](Thresholds/MultiAsymptotic.lean) a ambos lados cuando $t/\log n\to\infty$ y $t\le n$. Hay un criterio más general para escalas polinómicas y una [cota superior refinada](Thresholds/MultiFixed.lean) a parámetro fijo. La [cota inferior de la sección 33](Thresholds/AppRandom.lean) usa aristas aleatorias independientes.
* **Tamaño prohibido variable.** El [orden uniforme](Thresholds/MultiUniform.lean) es $\Theta(t^{e/S}n^{v-e/S})$ para los patrones completos que cumplen el criterio de la sección 25 del suplemento. Las constantes son independientes de $t$ desde $L_J<t$ hasta $t=n$. Con $h$ suficientemente grande la [cota inferior general](Thresholds/AppGrowing.lean) admite cualquier número de aristas del patrón fijo. La prueba elimina colores de uno en uno.
* **Patrones partidos y umbral reducido.** Para un patrón transversal con $e\le S^2$ aristas, elegir $h$ colores mejora la [cota inferior](Thresholds/PartCount.lean) por un factor $h^e$ en el régimen principal si $t>h^S L_J$. La prueba incluye las dependencias entre las ecuaciones. El [teorema para clases completas](Thresholds/PartOrder.lean) da orden $\Theta(n^{2m})$ para los tamaños $m,m,m$ frente a $m,m,t$ desde $t>L_m$, tomando $S=m^2$.
* **Recuento de patrones multipartitos completos.** Se [prueban las dos cotas](Thresholds/MultiOrder.lean) para el orden de crecimiento incluso en el caso de igualdad del primer tamaño. También se permite una condición más general que se comprueba al añadir cada par de clases. El ejemplo de tamaños $2,4,3$ frente a $2,6,t$ da orden $\Theta(n^7)$ para $t>L_3(12)$.
* **Bases partidas con copias sin restricciones.** La [construcción](Thresholds/PartBounds.lean) admite el factor de densidad $h$ y comprueba que deben quedar todos los ápices en una misma parte. Si la clase más grande de la base tiene tamaño $J$ y $J/S\to\rho$, [basta cualquier base](Thresholds/PartLimit.lean) estrictamente superior a $4(\Lambda/4)^\rho$ para $h=1$. Esta afirmación incluye el caso $J=o(S)$.
* **Lema 5.** La prueba parte de la dimensión de Krull y del ideal de anulación primo de cada componente. Funciona sobre todo cuerpo infinito y permite prescindir de la hipótesis de cono. Un ejemplo cubre subespacios diagonales sin ejes estándar.
* **Lema 6.** Se cuentan todas las componentes afines mediante una serie de Hilbert y se prueba la desigualdad ponderada para conjuntos finitos de soluciones. La sustitución conserva el número exacto de preimágenes incluso si la característica divide un peso. El ejemplo $yz=1$, $y^2+z^3=0$ alcanza la cota de cinco puntos en característica dos. La prueba probabilística cubre la elección de las ecuaciones auxiliares, las proyecciones del cono y el paso al sistema afín. Basta $q\ge5$, incluso en características dos y tres. En el ejemplo sobre $\mathbb F_{65536}$ con $S=2$ y $T=8$, la probabilidad de superar 939.524.096 puntos racionales es menor que $10^{-24}$.
* **Lema 8.** Para cada álgebra conmutativa de dimensión $\ell$ hay una sola lista de subespacios que funciona simultáneamente para todas las parejas. Se verifican ambas inclusiones, las dos codimensiones y la condición de igualdad cuando los factores coinciden. Basta $q>\ell$ o $q\ge 2\lceil\sqrt{\ell+2}\rceil$.
* **Lema 9.** Lean cuenta las parejas de subespacios que satisfacen todas las condiciones del artículo. Para $\ell\ge100$ la prueba da $9{,}05\ell^{3/2}$ en el término de error en lugar de $9{,}6\ell^{3/2}$. Con $q>2\ell$ la prueba admite también característica dos.
* **Lema 10.** Para $d\ge2$, $S\ge32$ y $q>2S$ potencia de primo, Lean prueba que el error relativo de tamaño es a lo sumo $2/\sqrt q$ con probabilidad de fallo a lo sumo $36/\sqrt q$, manteniendo la independencia de las evaluaciones. Se parte de los polinomios formales elegidos al azar. La cota puede ser trivial para $q$ pequeño. En el ejemplo $q=65537$ la probabilidad de éxito supera $55/64$ para cada $32\le S\le32768$. Con $q=65536$ y $32\le S\le32767$ es al menos $55/64$.
* **Lema 11.** Se demuestra la identidad de evaluación y la uniformidad sobre un subespacio afín de codimensión a lo sumo $S\sigma$. Se permiten aristas solapadas y basta $q\ge d-1$. La prueba conserva la hipótesis de independencia de las evaluaciones.
* **Teorema 12.** Se obtiene $\prod_i d_i/\prod_j w_j\ge2^{s-1}$ desde el aislamiento geométrico sobre la clausura algebraica. La formalización demuestra la equivalencia con el criterio de primo minimal y comprueba un ejemplo sobre $\mathbb F_2$ con $s=4$ y $N=b=25$. La barrera se aplica a los certificados locales del teorema.
* **Umbrales.** La prueba cubre las constantes 40 y 84 y los cuatro cruces de los productos para todo $s\ge2$. En la comparación con $9^s$ aparece el primer intervalo $4649\le s\le4656$, la inversión en 4657 y 4658 y el intervalo definitivo desde 4659. La construcción polinómica alternativa es estrictamente mejor, entre los $s\ge32$, exactamente de 32 a 38.

Se han comprobado además los cálculos de los cortes, la suma uniforme de las longitudes y los costes de la unión de sucesos. **Alcance.** La formalización cubre todos los resultados numerados. La sección 7 obtiene el orden de crecimiento por momentos factoriales y la sección 31 del suplemento refina el coeficiente superior principal para parámetros fijos. El teorema 12 se aplica a una clase concreta de certificados locales y no da una cota inferior sobre el verdadero umbral extremal.

Para pasar de tamaños de cuerpos finitos a enteros generales se incluye una [adaptación de Prime Number Theorem and More](PNT/README.md), proyecto organizado por Alex Kontorovich y Terence Tao. La prueba no da un umbral numérico para la existencia de un primo cercano. Se incluyen los créditos y la licencia Apache 2.0.

## Cómo repetirlo

Instala el gestor de versiones de [Lean](https://lean-lang.org/install/). Desde esta carpeta ejecuta los comandos siguientes. La primera descarga requiere acceso a la red y varios GB libres en el disco.

~~~sh
lake exe cache get
lake build
lake env lean Statements.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true FlagExamples.lean
lake env leanchecker --fresh -v Thresholds
~~~

Se fijan Lean y Mathlib 4.34.1. El tercer comando imprime los enunciados principales en el orden del artículo. El cuarto exige que las dependencias de 501 declaraciones y treinta y tres ejemplos coincidan exactamente con las registradas, comprueba cuatro casos de la transición 4656–4659 y rechaza cuatro certificados alterados (si todo pasa no imprime nada). El quinto confirma que hay ejemplos sobre el cuerpo de 32.768 elementos para longitudes 4 y 10.000 y comprueba un exponente de longitud impar. El último comando vuelve a pasar las declaraciones por el mismo kernel desde un entorno vacío, incluidas las dependencias.

No se usan `sorry`, `native_decide` ni axiomas propios. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. Los cálculos de comprobación de los intervalos se reducen en el kernel. Opcionalmente, `python3 -B -O crossover.py` reproduce los 81 certificados y comprueba que coinciden byte a byte con los utilizados por Lean. Los programas de Python del artículo se conservan como contraste.

Desde este directorio, el suplemento se puede recompilar con pdfLaTeX.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1797638400
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build supplement.tex
done
~~~

Se utilizó AI en el trabajo matemático, la formalización y la redacción.

