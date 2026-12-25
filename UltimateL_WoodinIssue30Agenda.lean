import UltimateL_WoodinIssue30RecognizeFront
/-!
# All simultaneous tasks form one countable set of the ambient model

The product uses the actual set Q of reals of K. Countability comes
from the two collapse bijections, not from external enumerations.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}


set_predicate Task / task_m (t a x p E) in M using Z.1 :=
  ⟪∃ i j, kpair0_sat_l(t,i,j) ∧ kpair0_sat_l(i,a,x) ∧ kpair0_sat_l(j,p,E)⟫

include C in
theorem task_unique {t a x p E a' x' p' E' : M.Domain}
    (h : Task (M:=M) t a x p E) (g : Task (M:=M) t a' x' p' E') :
    a = a' ∧ x = x' ∧ p = p' ∧ E = E' := by
  obtain ⟨i,j,s,u,v⟩ := h
  obtain ⟨i',j',s',u',v'⟩ := g
  obtain ⟨rfl,rfl⟩ := I.injective s s'
  obtain ⟨rfl,rfl⟩ := I.injective u u'
  obtain ⟨rfl,rfl⟩ := I.injective v v'
  exact ⟨rfl,rfl,rfl,rfl⟩

include C in
theorem task_exists (a x p E : M.Domain) : ∃ t, Task (M:=M) t a x p E := by
  obtain ⟨i,h⟩ := I.total a x
  obtain ⟨j,g⟩ := I.total p E
  obtain ⟨t,s⟩ := I.total i j
  exact ⟨t,i,j,s,h,g⟩

include C in
theorem count_sub {A B : M.Domain} (count : M.CardinalLessOrEqual I B w)
    (sub : M.MemberSubset A B) : M.CardinalLessOrEqual I A w := by
  obtain ⟨g,h⟩ := count
  obtain ⟨i,j⟩ := ZF.exists_inclusionInjection Z I sub
  exact ZF.exists_compositionInjection Z I j h

namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

def Agenda (Q : D.right.Domain) (B : D.left.Domain) (T : M.Domain) : Prop :=
  M.CardinalLessOrEqual I T w ∧ ∀ t, M.mem t T ↔
    ∃ (a : D.left.Domain) (x : M.Domain) (p E : D.left.Domain), D.left.mem a s.stages.l ∧ M.mem x Q.val ∧
      D.left.mem p B ∧ Task (M:=M) t a.val x p.val E.val

theorem agenda (hw : M.IsOmega w) (cx : M.CardinalLessOrEqual I X w)
    (cy : M.CardinalLessOrEqual I Y w) (Q : D.right.Domain) (B : D.left.Domain) :
    ∃ T, s.Agenda Q B T := by
  obtain ⟨_,ix⟩ := cx
  obtain ⟨_,iy⟩ := cy
  have cw := ZF.exists_compositionInjection Z I D.ontoW.1 ix
  have ck := ZF.exists_compositionInjection Z I D.ontoK.1 iy
  let L := s.stages.l
  have cl := count_sub (C:=C) cw (D.ground.trans _ L.property)
  have cq := count_sub (C:=C) ck (D.tower.trans _ Q.property)
  have cb := count_sub (C:=C) cw (D.ground.trans _ B.property)
  let l := L.val
  let r := Q.val
  let c := B.val
  let U := D.W
  obtainₛ X₁,first := ⟪l × r⟫ using I
  obtainₛ Y₁,last := ⟪c × U⟫ using I
  obtainₛ T,pack := ⟪X₁ × Y₁⟫ using I
  refine ⟨T,ZF.countable_product_l I Z hw (ZF.countable_product_l I Z hw cl cq first)
    (ZF.countable_product_l I Z hw cb cw last) pack,?_⟩
  intro t
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,z⟩ := (pack t).mp h
    obtain ⟨a,ha,x,hx,g⟩ := (first i).mp hi
    obtain ⟨p,hp,E,hE,f⟩ := (last j).mp hj
    exact ⟨⟨a,D.ground.trans _ L.property _ ha⟩,x,⟨p,D.ground.trans _ B.property _ hp⟩,
      ⟨E,hE⟩,ha,hx,hp,i,j,z,g,f⟩
  · rintro ⟨a,x,p,E,ha,hx,hp,i,j,z,g,f⟩
    exact (pack t).mpr ⟨i,(first i).mpr ⟨a.val,ha,x,hx,g⟩,
      j,(last j).mpr ⟨p.val,hp,E.val,E.property,f⟩,z⟩


theorem first_real (Q : D.right.Domain)
    (act : Formula.satisfies
      (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m) :
    ∃ x, M.mem x Q.val := by
  have j := (KPi.models_iff_l.mp D.tower.native).1
  let n := D.wRight
  let U := kp_pair_l j
  simp only [actual_m,baire_sat_l U j.1] at act
  change Baire_d U n Q at act
  obtainₛ A,prod := ⟪n ×ₖ n⟫
  obtainₛ f,defn := ⟪p ∈ A | ∃ i ∈ n, kpair0_sat_l(p,i,i)⟫ via₀ j
  have self i (hi : D.right.mem i n) : Entry_d D.right i i f := by
    obtain ⟨p,r⟩ := U.total i i
    exact ⟨p,r,(defn p).mpr ⟨(prod p).mpr ⟨i,hi,i,hi,r⟩,i,hi,r⟩⟩
  have out i y (h : Entry_d D.right i y f) : D.right.mem i n ∧ i = y := by
    obtain ⟨p,r,hp⟩ := h
    obtain ⟨a,ha,s⟩ := ((defn p).mp hp).2
    obtain ⟨rfl,rfl⟩ := U.injective r s
    exact ⟨ha,rfl⟩
  refine ⟨f.val,(act.2 f).mpr ⟨⟨?_,fun i a b ia ib =>
      (out i a ia).2.symm.trans (out i b ib).2⟩,?_,fun i hi => ⟨i,hi,self i hi⟩⟩⟩
  · intro p hp
    obtain ⟨a,_,s⟩ := ((defn p).mp hp).2
    exact ⟨a,a,s⟩
  · exact fun i => ⟨fun hi => ⟨i,self i hi⟩,fun ⟨y,h⟩ => (out i y h).1⟩

theorem Agenda.inhabited {s : SmallFactor D Λ V b R ψ} {Q : D.right.Domain}
    {A B S : D.left.Domain} {T : M.Domain}
    (h : s.Agenda Q B T) (hw : M.IsOmega w) (q : OnStages Φ)
    (act : Formula.satisfies
      (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m)
    (whole : Standard s.native D.wLeft s.stages.l A B S) : ∃ t, M.mem t T := by
  obtain ⟨x,hx⟩ := first_real Q act
  obtain ⟨a,P,H,⟨al,_,_,_,std,gen⟩,_⟩ := s.start hw q
  obtain ⟨p,hp⟩ := gen.inhabited
  have sub := (v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).transitive _ al
  have pb := std.subset whole sub _ (gen.proper p hp).1
  obtain ⟨t,code⟩ := task_exists (C:=C) a.val x p.val P.val
  exact ⟨t,(h.2 t).mpr ⟨a,x,p,P,al,hx,pb,code⟩⟩

end SmallFactor
#print axioms SmallFactor.Agenda.inhabited
#print axioms SmallFactor.agenda
end UltimateL.Intro.WeakCollapse.Steel66
