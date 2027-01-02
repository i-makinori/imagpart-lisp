import ImagpartLisp.Eval
/-! # Lisp で書いた Lisp -/
namespace ImagpartLisp

/-- Lisp で書いた評価器の4つの函数。互いを呼び合う。 -/
def defs : List (String × SExp) := [
  ("look", parse! "(lambda (x y) (cond ((eq (car (car y)) x) (cdr (car y))) ('t (look x (cdr y)))))"),
  ("evcon", parse! "(lambda (c a) (cond ((eq (eval (car (car c)) a) 'nil) (evcon (cdr c) a))
                              ('t (eval (car (cdr (car c))) a))))"),
  ("bind", parse! "(lambda (p r a b) (cond ((atom p) b)
            ('t (bind (cdr p) (cdr r) a (cons (cons (car p) (eval (car r) a)) b)))))"),
  ("eval", parse! "(lambda (e a) (cond
   ((atom e) (look e a))
   ((atom (car e)) (cond
      ((eq (car e) 'quote) (car (cdr e)))
      ((eq (car e) 'cond)  (evcon (cdr e) a))
      ((eq (car e) 'atom)  (atom (eval (car (cdr e)) a)))
      ((eq (car e) 'car)   (car (eval (car (cdr e)) a)))
      ((eq (car e) 'cdr)   (cdr (eval (car (cdr e)) a)))
      ((eq (car e) 'cons)  (cons (eval (car (cdr e)) a) (eval (car (cdr (cdr e))) a)))
      ((eq (car e) 'eq)    (eq (eval (car (cdr e)) a) (eval (car (cdr (cdr e))) a)))
      ('t (eval (cons (look (car e) a) (cdr e)) a))))
   ((eq (car (car e)) 'label)
      (eval (cons (car (cdr (cdr (car e)))) (cdr e)) (cons (cons (car (cdr (car e))) (car e)) a)))
   ((eq (car (car e)) 'lambda)
      (eval (car (cdr (cdr (car e)))) (bind (car (cdr (car e))) (cdr e) a a)))))")]

/-- `prog` を「Lisp で書いた eval」に渡す式を作る。 -/
def onLisp (prog : SExp) : SExp :=
  .list (.list [.sym "lambda", .list (defs.map fun d => .sym d.1),
                .list [.sym "eval", prog.q, SExp.q (.sym "nil")]]
         :: defs.map fun d => d.2.q)

def PROG : SExp := parse! "((label append (lambda (x y) (cond ((atom x) y)
                 ('t (cons (car x) (append (cdr x) y)))))) '(a b) '(c d))"

/-- 検査に使うプログラム。 -/
def tests : List (String × SExp) := [
  ("append", PROG),
  ("reverse", parse! "((label rev (lambda (x y) (cond ((atom x) y) ('t (rev (cdr x) (cons (car x) y)))))) '(a b c d) 'nil)"),
  ("self-pair", parse! "((lambda (x) (cons x x)) '(a b))"),
  ("quine", parse! "((lambda (x) (cons x (cons (cons 'quote (cons x 'nil)) 'nil))) '(lambda (x) (cons x (cons (cons 'quote (cons x 'nil)) 'nil))))"),
  ("equal", parse! "((label same (lambda (x y) (cond ((atom x) (eq x y)) ((atom y) 'nil) ((same (car x) (car y)) (same (cdr x) (cdr y))) ('t 'nil)))) '(a (b c)) '(a (b c)))"),
  ("dynamic", parse! "((lambda (x) ((lambda (f) ((lambda (x) (f 'nil)) 'b)) '(lambda (u) x))) 'a)")]

end ImagpartLisp
