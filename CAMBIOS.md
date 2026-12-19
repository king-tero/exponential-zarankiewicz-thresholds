# Cambios de la edición del 19 de diciembre de 2026

Se mantienen los enunciados principales, los parámetros de la construcción, las constantes 40 y 84 y la definición de los productos usados en las cuatro comparaciones.

* **Lema 10.** La ecuación (13) separa el error del lema 9 del coste $l-1$ de los coeficientes. Se conserva explícitamente $+A$ al acotar $\phi$ y se suman los términos de todas las longitudes. Para $S\ge32$ y $q>2S$ primo la contribución normalizada total es a lo sumo $35q^{-\sqrt S/5}$.
* **Lemas 5, 6, 8, 9 y 11.** Se precisan el rango geométrico, los sucesos de contención, los cambios de variables, el coste del recuento y la separación de los productos simétricos. Se distinguen varios símbolos que tenían usos distintos.
* **Escala de los umbrales.** Se distinguen los cruces de los enunciados de los correspondientes a los productos de grados. Se explica la monotonía empleada por el cálculo entero y se indica la mejora adicional disponible para $32\le s\le38$.
* **Aplicaciones.** Se explicitan el caso de bases no partitas, el alcance de las desigualdades para bases partitas y el uso del teorema de altura en el teorema 12. Se ordena la bibliografía y se añade la referencia de Yang.
* **Reproducción.** Los programas añaden comprobaciones del exponente del lema 10, la suma uniforme y las dos ramas de la construcción. Las guías separan los comandos de Python, indican la versión mínima y dan alternativas para comprobar las huellas SHA-256.
* **Presentación.** El PDF incluye el título y el autor en los metadatos. La declaración de uso de AI figura en el artículo y en las dos guías.

## Verificación en Lean 4

* Los doce resultados numerados tienen demostración formal. La página 18 del artículo conecta cada resultado con el código y con las secciones del suplemento. La sección 41 del suplemento explica la correspondencia de definiciones y cuantificadores.
* El texto precisa que se colorean los conjuntos de tamaño $d$ con colores en $[q]$ y enuncia el lema 9 en el rango $\ell\ge4$ empleado en el artículo. La versión formal añade los tres casos menores y mejora la constante de la rama larga de 9,6 a 9,05.
* La demostración de la cota afín, el cambio de variables en característica pequeña y la prueba del corolario 4(3) se desarrollan en el suplemento. El índice de Lean permite examinar directamente los enunciados de los resultados principales.

