import UltimateL_FullSealing

/-!
# A first-order statement of Tower Sealing inside V[J]

The four parameters are the actual generic J, a checked rank Vθ, the
checked ground membership-comparison table, and checked Γ. No symbol
for a class embedding is added to the language. The recursive value
relation is defined on the internal set of bounded representatives.
Its uniqueness is by membership induction *inside the extension*.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

section Syntax

set_predicate Allowed / allowed_m (V H A) in E :=
  ⟪∀ g, g ∈ A ↔ g ∈ V ∧ ∃ a ∈ H, fn0_sat_l(a,V,g)⟫

set_predicate Value / value_m (q f g x) in E :=
  ⟪∃ b, rd_entry0_sat_l(g,b,q) ∧ rd_entry0_sat_l(b,x,f)⟫

set_predicate Diagram / diagram_m (H T A q f) in E :=
  ⟪(∀ g ∈ A, ∃ x, Value(q,f,g,x)) ∧
    ∀ g ∈ A, ∀ x, Value(q,f,g,x) →
      ∀ y, y ∈ x ↔ ∃ h ∈ A, fe_selected_sat_l(H,T,h,g) ∧ Value(q,f,h,y)⟫

set_predicate Constant / constant_m (V H A a g) in E :=
  ⟪g ∈ A ∧ ∃ p ∈ H, fn0_sat_l(p,V,g) ∧ ∀ z ∈ p, rd_entry0_sat_l(z,a,g)⟫

set_predicate Reads / reads_m (V H A q f a x) in E :=
  ⟪∃ g, Constant(V,H,A,a,g) ∧ Value(q,f,g,x)⟫

variable (Z : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Seals / seals_m (a:4) bound in E using I, Z.1 satisfies seals_sat_l :=
  ⟪∃ A q f w R x, Allowed(a[1] ,a[0] ,A) ∧ Diagram(a[0] ,a[2] ,A,q,f) ∧
    Reads(a[1] ,a[0] ,A,q,f,a[3] ,x) ∧ baire_sat_l(w,R) ∧ topGamma_sat_l(w,R,x)⟫

set_predicate Compatible / compatible_m (x A q f q' f') in E :=
  ⟪∀ g ∈ A, Value(q,f,g,x) → ∀ y, Value(q',f',g,y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

end Syntax

/-- Two solutions to the representative recursion give the same answer
at each point, even if quotient carriers or maps differ. The induction
is on a value, not on the external membership relation of the model. -/
theorem diagram_unique (Z : E.Models ZF) {H T A q f q' f' : E.Domain}
    (d : Diagram (E := E) H T A q f) (d' : Diagram (E := E) H T A q' f')
    {g x y} (hg : E.mem g A) (left : Value (E := E) q f g x)
    (right : Value (E := E) q' f' g y) : x = y := by
  let ρ : Env E 5 := ⟨fun i => [A,q,f,q',f'].get i,fun _ => A⟩
  let φ : UnarySchema 5 := {code := closedₛ
    (compatible_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))}
  have sat t : φ.denote ρ t ↔ Compatible (E := E) t A q f q' f' := by
    exact compatible_sat_l Z.1 (ρ.push t) .newest (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5)
  apply (sat x).mp (ZF.mem_ind_l E Z (kp_pair_l (ZF.modelsKP Z)) φ ρ ?_ x) g hg left y right
  intro a ih
  apply (sat a).mpr
  intro p hp pa b pb
  apply Z.1.eq_of_same_members
  intro t
  constructor
  · intro ta
    obtain ⟨s,hs,sp,st⟩ := (d.2 p hp a pa t).mp ta
    obtain ⟨v,sv⟩ := d'.1 s hs
    have eq := (sat t).mp (ih t ta) s hs st v sv
    exact eq.symm ▸ (d'.2 p hp b pb v).mpr ⟨s,hs,sp,sv⟩
  · intro tb
    obtain ⟨s,hs,sp,st⟩ := (d'.2 p hp b pb t).mp tb
    obtain ⟨v,sv⟩ := d.1 s hs
    have va := (d.2 p hp a pa v).mpr ⟨s,hs,sp,sv⟩
    have eq := (sat v).mp (ih v va) s hs sv t st
    exact eq ▸ va

section Valuation

variable (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U V W Q T : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (e : FullMap M E)
    {H A q C L D f : E.Domain}
    (hH : ∀ y, E.mem y H ↔ ∃ a, J a ∧ e.map a = y)
    (table : Fe_table_d (M := M) false V P V W Q T)
    (quot : Fe_quotient_d Z (G := J) e.map V A q C L) (iso : Wc_iso_d C L D f)

include Z ZE hH quot in
theorem allowed_iff : Allowed (E := E) (e.map V) H A := by
  obtain ⟨B,hB⟩ := fe_allowed_exists_l ZE (e.map V) (e.map V) H
  intro x
  rw [← hB x,quot.representatives]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact (fe_allowed_read_l Z.1 ZE.1 e.map e.inj e.full hH hB r.graph).mpr
      ⟨hr.1,r.condition,r.generic,hr.2⟩
  · intro hx
    obtain ⟨r,hr,fn,eq⟩ := fe_allowed_rep_l Z ZE.1 e.map e.inj e.full hH hB hx
    exact ⟨r,⟨hr,fn⟩,eq⟩

include Z ZE hH table quot iso g in
/-- The actual quotient and Mostowski map satisfy the single first-order
recursion, with no postulate about class embeddings. -/
theorem diagram_of_collapse :
    Diagram (E := E) H (e.map T) A q f := by
  have edge {a b c d} (ab : Rd_entry_d (M := E) a b q)
      (cd : Rd_entry_d (M := E) c d q) :
      Rd_entry_d (M := E) b d L ↔ Fe_selected_d (M := E) H (e.map T) a c := by
    obtain ⟨r,hr,rfl⟩ := (quot.representatives a).mp (quot.function.bound_l ab).1
    obtain ⟨s,hs,rfl⟩ := (quot.representatives c).mp (quot.function.bound_l cd).1
    exact (quot.membership r s b d hr hs ab cd).trans
      (fe_selected_atom_l Z ZE.1 e.map e.inj e.full hH table
        (fun p hp => (g.proper p hp).1) hr.1 hs.1 hr.2 hs.2).symm
  constructor
  · intro a ha
    obtain ⟨b,hb,ab⟩ := quot.function.2.1 a ha
    obtain ⟨x,_,bx⟩ := iso.function.2.1 b hb
    exact ⟨x,b,ab,bx⟩
  · rintro a _ x ⟨b,ab,bx⟩ y
    have hb := (quot.function.bound_l ab).2
    have hx := (iso.function.bound_l bx).2
    constructor
    · intro yx
      have hy := iso.transitive x hx y yx
      obtain ⟨c,hc,cy⟩ := iso.onto _ hy
      obtain ⟨s,sc⟩ := (quot.range c).mp hc
      exact ⟨s,(quot.function.bound_l sc).1,
        (edge sc ab).mp ((iso.member c hc b hb y hy x hx cy bx).mpr yx),c,sc,cy⟩
    · rintro ⟨s,_,sa,c,sc,cy⟩
      exact (iso.member c (quot.function.bound_l sc).2 b hb y
        (iso.function.bound_l cy).2 x hx cy bx).mp ((edge sc ab).mpr sa)

include Z ZE quot in
theorem read_constant {a : M.Domain} {b : E.Domain}
    (const : Constant (E := E) (e.map V) H A (e.map a) b) :
    ∃ r : Ft_rep_m I J, Fe_bounded_d Z V r ∧ e.map r.graph = b ∧ Ft_const_d I a r := by
  obtain ⟨inside,p,hp,fn,values⟩ := const
  obtain ⟨r,hr,rfl⟩ := (quot.representatives b).mp inside
  have fn' := (fe_fn_image_l Z.1 ZE.1 e.map e.inj e.full _ _ _).mp hr.2
  have eq := fn.domain_eq_l ZE.1 fn'
  subst p
  refine ⟨r,hr,rfl,fun z hz => ?_⟩
  exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1 z a r.graph).mpr
    (values _ ((image_member_l e.map e.inj e.full).mpr hz))

variable (points : ∀ p, J p → ∃ z, M.mem z p)
    (small : ∀ p, J p → M.mem p V)
    {θ : M.Domain} (lim : M.IsLimitOrdinal θ) (rank : V_d I θ V)

include Z small lim rank g in
theorem bounded_constant {a : M.Domain} (ha : M.mem a V) :
    ∃ r : Ft_rep_m I J, Fe_bounded_d Z V r ∧ Ft_const_d I a r := by
  obtain ⟨r,hr⟩ := ft_const_rep_l Z g a
  have dom := small r.condition r.generic
  obtainₛ S, hs := ⟪{a}⟫
  have low := ZF.v_doubleton_mem_l Z I lim rank ha ha (p := S)
    (fun x => (hs x).trans ⟨Or.inl,fun h => h.elim id id⟩)
  have fn : M.IsSetFunctionFromTo I r.graph r.condition S :=
    ⟨r.function,r.domain,fun x hx => ⟨a,(hs _).mpr rfl,hr x hx⟩⟩
  obtain ⟨Y,hy,dy,sy⟩ := v_joint_bound_l I rank dom low
  have graph := v_relation_mem_l I rank lim hy (F := r.graph) (fun p hp => by
    obtain ⟨x,hx,y,hy',pair⟩ := (fn0_of_function_l (ZF.modelsKP Z) fn).1 p hp
    exact ⟨x,dy _ hx,y,sy _ hy',pair⟩)
  exact ⟨r,⟨graph,fn0_of_function_l (ZF.modelsKP Z)
    ⟨r.function,r.domain,fun x hx => ⟨a,ha,hr x hx⟩⟩⟩,hr⟩

include Z ZE quot hH iso points small lim rank in
/-- The internal value of a constant graph is exactly the genuine
Mostowski image of the constant representative. -/
theorem reads_iff {a : M.Domain} (ha : M.mem a V)
    {ja : (ft_structure_l Z order g).Domain} (im : Ft_image_d Z order g a ja)
    (x : E.Domain) :
    Reads (E := E) (e.map V) H A q f (e.map a) x ↔
      Fe_collapse_d Z order g e.map V q f ja x := by
  constructor
  · rintro ⟨b,cb,d,bd,dx⟩
    obtain ⟨r,hr,rfl,co⟩ := read_constant Z ZE e quot cb
    have im' : Ft_image_d Z order g a (ft_class_l Z order g r) := ⟨r,co,rfl⟩
    exact ⟨d,⟨r,hr,(ft_image_eq_l Z order g points im' im).mpr rfl,bd⟩,dx⟩
  · intro val
    obtain ⟨r,hr,co⟩ := bounded_constant Z g small lim rank ha
    have im' : Ft_image_d Z order g a (ft_class_l Z order g r) := ⟨r,co,rfl⟩
    have inside := (quot.representatives _).mpr ⟨r,hr,rfl⟩
    obtain ⟨b,hb,rb⟩ := quot.function.2.1 _ inside
    obtain ⟨y,_,by'⟩ := iso.function.2.1 _ hb
    have val' : Fe_collapse_d Z order g e.map V q f ja y :=
      ⟨b,⟨r,hr,(ft_image_eq_l Z order g points im' im).mpr rfl,rb⟩,by'⟩
    have eq := (val'.equality_l Z order g quot iso val).mp rfl
    subst y
    refine ⟨e.map r.graph,⟨inside,e.map r.condition,(hH _).mpr ⟨_,r.generic,rfl⟩,
      (fe_fn_image_l Z.1 ZE.1 e.map e.inj e.full _ _ _).mp hr.2,?_⟩,b,rb,by'⟩
    intro t ht
    obtain ⟨z,hz,rfl⟩ := (e.full _ t).mp ht
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1 z a r.graph).mp
      (co z hz)

include Z ZE quot hH iso points small lim rank table in
/-- Read the first-order code in either direction. In particular an
alternative recursive diagram cannot certify the wrong Γ. -/
theorem seals_iff {Γ : M.Domain} (low : M.mem Γ V)
    {jΓ : (ft_structure_l Z order g).Domain} (im : Ft_image_d Z order g Γ jΓ) :
    Seals ZE (fun k => [H,e.map V,e.map T,e.map Γ].get k) ↔
      ∃ w R x, Fe_collapse_d Z order g e.map V q f jΓ x ∧
        Baire_d (kp_pair_l (ZF.modelsKP ZE)) w R ∧ TopGamma (M := E) w R x := by
  have allowed := allowed_iff Z ZE e hH quot
  have d := diagram_of_collapse Z ZE g e hH table quot iso
  have bridge := reads_iff Z ZE order g e hH quot iso points small lim rank low im
  constructor
  · rintro ⟨A',q',f',w,R,x,hA,d',⟨b,hb,bx⟩,real,good⟩
    have eq : A' = A := ZE.1.eq_of_same_members _ _ (fun t => (hA t).trans (allowed t).symm)
    subst A'
    obtain ⟨y,by'⟩ := d.1 b hb.1
    have eqx := diagram_unique ZE d' d hb.1 bx by'
    subst y
    exact ⟨w,R,x,(bridge x).mp ⟨b,hb,by'⟩,real,good⟩
  · rintro ⟨w,R,x,hx,real,good⟩
    exact ⟨A,q,f,w,R,x,allowed,d,(bridge x).mpr hx,real,good⟩

end Valuation
end UltimateL.Sealing

