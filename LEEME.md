# Umbrales exponenciales en los problemas de Zarankiewicz, Turán y Ramsey

**Bernardo Quintero** · 19 de diciembre de 2026 · [Contacto](mailto:bernardo.quintero@gmail.com)

[Artículo en inglés](thresholds.pdf) · [Fuente LaTeX](thresholds.tex) · [Comparaciones enteras](finite.py) · [Comprobaciones algebraicas](verify24.py) · [Cambios de esta edición](CAMBIOS.md)

[Pruebas en Lean](lean/LEEME.md) · [Suplemento matemático](lean/supplement.pdf)

## Qué determina el artículo

Se estudia cuánto debe crecer la parte de tamaño $t$ para alcanzar la potencia clásica de Kővári, Sós y Turán. Los teoremas 1 y 2 dan condiciones suficientes para todo $s\ge2$. El término de error tiende a cero uniformemente cuando $n^{1/s}$ tiende a infinito.

* Con las clases prescritas, si $a\ge1$, $1\le m\le n^a$ y $t>2^{s+40\sqrt{as}}$, entonces $z(m,n;s,t)\ge(1-o(1))mn^{1-1/s}$.
* En grafos ordinarios, si $t>\Lambda^s2^{84\sqrt{s}}$, entonces $\mathrm{ex}(n,K_{s,t})\ge(1/2-o(1))n^{2-1/s}$, donde $\Lambda=4(135/16)^{1/16}\approx4{,}57034$.

| Problema | Base anterior | Base del artículo |
| --- | ---: | ---: |
| Zarankiewicz con clases prescritas y $m=n$ | 3 | 2 |
| Turán ordinario, ambas orientaciones | 9 | $\Lambda$ |
| Ramsey diagonal multicolor para grafos | 27 | $\Lambda$ |
| Ramsey frente a una clique con al menos tres colores que evitan la biclique | 9 | $\Lambda$ |
| Recuento de cliques | 27 en un intervalo restringido | $\Lambda$ hasta el tamaño $s+1$ |

La tabla compara los términos dominantes de las condiciones suficientes de [Bukh](https://arxiv.org/abs/2107.04167) y de [Chen, Liu, Yang y Ye](https://arxiv.org/abs/2510.07997v3) con los de esta construcción. La mejora es asintótica en $s$. El caso diagonal $K_{4,4}$ sigue abierto. El límite del teorema 12 se aplica a una clase concreta de argumentos por productos de grados ponderados.

## Verificación formal

Los doce resultados numerados tienen demostración en Lean 4. El [índice de enunciados](lean/Statements.lean) permite leer las declaraciones en el orden del artículo. Por ejemplo, [los teoremas 1 a 3](lean/Thresholds/PaperMain.lean) muestran las configuraciones prohibidas, el orden de los cuantificadores y el producto exacto de grados. La última sección del [suplemento](lean/supplement.pdf) explica la traducción de las definiciones. Los programas de Python ofrecen comprobaciones numéricas opcionales.

## Cuándo mejoran los productos

Los productos de grados de las secciones 3 y 6 son más precisos que las fórmulas uniformes de los enunciados. Los intervalos de la tabla son exactos para esos productos. Se comparan con potencias puras, sin los factores adicionales de las cotas bibliográficas.

| Producto en el caso equilibrado | Menor que $(s-1)!$ | Menor que la potencia de referencia |
| --- | --- | --- |
| Clases prescritas, $a=1$ | $s\ge51$ | $s\ge1318$ para $3^s$ |
| Grafo ordinario | $s\ge252$ | $4649\le s\le4656$ o $s\ge4659$ para $9^s$ |

Un salto de redondeo invierte la segunda comparación en $4657$ y $4658$. Las fórmulas uniformes de los teoremas 1 y 2 quedan por debajo de $3^s$ y $9^s$ desde $4676$ y $7383$, respectivamente. La condición $t>4{,}571^s$ solo se deduce de la segunda fórmula para $s$ muy grande. La sección 1 cuantifica esta diferencia.

## Guía de lectura

1. Las secciones 2 y 3 demuestran el teorema 1. Se revelan primero las partes homogéneas. En el lema 6 se cuentan las restricciones en toda la órbita de Frobenius al fijar el subespacio racional.
2. Los lemas 8 y 9 controlan pares de subespacios con producto coordenada a coordenada de dimensión pequeña. La prueba del lema 9 incluye las constantes de las dos ramas del error.
3. En la sección 5, $P=\lceil S/16\rceil$, $R=\lceil S/4\rceil$ y $L_0=R+w$. Por ejemplo, para $d=2$ y $S=32$ se tiene $w=120$ y $L_0=128$. La ecuación (13) contabiliza el coste de los coeficientes y la pérdida de rango. El lema 10 suma sobre todas las longitudes para obtener una cota uniforme.
4. La sección 6 controla simultáneamente todas las listas del espacio ambiente. Para $d=2$ se usa la construcción principal desde $S=32$ y la de grado $8S^2$ por debajo de 32. Esta última también da una cota menor entre 32 y 38. Se conserva la definición de $L_2$ en las comparaciones.
5. La sección 7 trata patrones, cliques e hipergrafos. La sección 8 emplea el octavo momento para Ramsey con tres o más colores que evitan la biclique. La sección 9 demuestra la barrera local.

## Reproducción

Los dos programas usan la biblioteca estándar de Python 3.8 o posterior. Ejecuta el bloque desde el directorio descomprimido. En macOS sustituye la primera línea por `shasum -a 256 -c SHA256SUMS`.

~~~sh
sha256sum -c SHA256SUMS
python3 -B -O verify24.py
python3 -B -O finite.py
~~~

[verify24.log](verify24.log) recoge 1.514.512 casos del lema 9, 958.927 de la identidad del lema 10 y otros 87.572 de su cota para el exponente. El barrido adicional incluye el mínimo admisible de $L_0$ y detecta la necesidad del término $+A$. También comprueba la constante 35 de la suma uniforme, 2.997 identidades de grados, la desigualdad de Ramsey y, como control separado, 953.250 patrones de la coloración por norma cúbica sobre $\mathbb F_5$.

[finite.log](finite.log) distingue 48.129 casos de la construcción principal, 11.865 de la alternativa y 9.999 de clases prescritas. Comprueba las cotas de los teoremas en una muestra que incluye los 30 valores ordinarios por debajo de 32 y valores de $a$ distintos de uno. Para los cruces, divide los dos lados por $2^s$ o $4^s$ y aplica la monotonía dentro de cada rama. El programa subdivide únicamente los intervalos cuyos extremos no deciden la comparación. Separa el cambio de fórmula entre 31 y 32. Las estimaciones analíticas justifican las colas infinitas.

Para compilar en un directorio separado hace falta pdfLaTeX con los paquetes del preámbulo. La fuente incluye la bibliografía.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1797638400
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build thresholds.tex
done
~~~

## Uso de AI

Se utilizó AI de forma sustancial en la exploración matemática, el desarrollo de las demostraciones, la búsqueda bibliográfica, la revisión crítica, la formalización, los cálculos y la redacción. Las demostraciones matemáticas son independientes de las comprobaciones de Python.
