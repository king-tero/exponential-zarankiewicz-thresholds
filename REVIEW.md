# Guía para la revisión de R24.3

**Bernardo Quintero** · 19 de diciembre de 2026

El [artículo](thresholds.pdf) tiene 19 páginas. La página 18 enlaza los doce resultados numerados con sus pruebas. El [suplemento](lean/supplement.pdf) explica los argumentos alternativos y varias extensiones. Su sección 41 da la correspondencia entre la notación del texto y las definiciones formales.

## Comprobación recomendada

Desde el directorio extraído, con Python 3.8 o posterior y el gestor de herramientas de Lean instalado, se pueden reproducir las comprobaciones con estos comandos.

~~~sh
sha256sum -c SHA256SUMS
python3 -B -O verify24.py
python3 -B -O finite.py
python3 -B -O lean/crossover.py
cd lean
lake exe cache get
lake build
lake env lean Statements.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true FlagExamples.lean
lake env leanchecker --fresh -v Thresholds
~~~

Para una primera lectura basta abrir [Statements.lean](lean/Statements.lean) y seguir las declaraciones. Las cinco entradas más cercanas al texto se encuentran en [PaperMain](lean/Thresholds/PaperMain.lean), [PaperGeometry](lean/Thresholds/PaperGeometry.lean), [PaperFlags](lean/Thresholds/PaperFlags.lean), [PaperApplications](lean/Thresholds/PaperApplications.lean) y [PaperPartite](lean/Thresholds/PaperPartite.lean).

## Puntos que merecen atención

1. En el teorema 1 se fijan los papeles de filas y columnas. En el teorema 2 un único grafo simple excluye las dos orientaciones. En ambos casos se elige el umbral de $n^{1/s}$ antes que los restantes parámetros.
2. El entero del teorema 3 se calcula con sus dos ramas, sus techos y su parte entera. La coloración se fija antes de cuantificar sobre las listas de aristas y los patrones de colores. La versión en el artículo se enuncia para primos. La prueba subyacente admite potencias de primo.
3. El lema 6 controla las componentes afines y la cardinalidad geométrica sobre la clausura algebraica. El suplemento desarrolla la prueba mediante series de Hilbert. El teorema 12 requiere aislamiento local para toda selección de $s$ ecuaciones. Su conclusión limita el producto de grados de este método.
4. El lema 9 se usa desde $\ell=4$. Lean incluye todas las longitudes positivas y permite $9{,}05\ell^{3/2}$ desde 100. El manuscrito conserva $9{,}6\ell^{3/2}$. En el lema 10, `Paper.clean_uniform` con $J=S$ controla simultáneamente los dos errores.
5. En el corolario 4 el orden de Ramsey diagonal es un mínimo probado. El argumento del momento de orden 16 para 4(3) cubre también $2\le s\le7$. Las copias no inducidas conservan los vértices aislados. En el corolario 7 se respetan las clases prescritas.

## Qué se ha verificado

La compilación local reconstruyó todos los módulos de este paquete con las dependencias fijadas ya disponibles. Lean 4.34.1 completó 4.329 tareas. [Checks.lean](lean/Checks.lean) controla los axiomas de 501 declaraciones y 33 ejemplos. [FlagExamples.lean](lean/FlagExamples.lean) añade dos controles. Solo se admiten `propext`, `Classical.choice` y `Quot.sound`. La biblioteca no contiene huecos de prueba, axiomas añadidos ni `native_decide`.

El último comando repite la comprobación de las declaraciones e importaciones en un entorno vacío con el mismo kernel. El índice permite evaluar si las definiciones formales capturan los enunciados del manuscrito. El kernel no comprueba la traducción del texto en lenguaje natural, la prioridad bibliográfica ni cada paso de las demostraciones alternativas del artículo.

Las comprobaciones de Python se ejecutan también sin optimización. Las instrucciones de compilación de los PDF figuran en las guías del [artículo](README.md) y del [suplemento](lean/README.md). La huella SHA-256 de `thresholds.pdf` es `e3e64c1b2eb6bdac4fd9b4ef0c350b784642b1770ba14f65e8ed693c0bf0891d`.

