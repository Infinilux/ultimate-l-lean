import UltimateL_FirstEscape

/-! # The selected set across matched extensions

Use the same relative Jensen domain on both sides. This moves the
ordinal-free selection even when the surrounding powersets differ.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open InnerModel.Relative
variable {M N D : Structure.{u}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable {R Γ B A S : M.Domain}

noncomputable def pickFormula : Formula 1 4 :=
  selectedSet_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)

theorem pick_closed : pickFormula.FreeClosed :=
  selectedSet_m_freeClosed _ _ _ _ rfl rfl rfl rfl

def args (i : Fin 4) : Term 5 := [.bound 0,.bound 1,.bound 2,.bound 3].get i

set_predicate Inputs / inputs_m (R Γ B A S) in M using Z.1,(ZF.modelsKP Z) :=
  ⟪(∃ p, pair_sat_l(p,Γ,R) ∧ tc_sat_l(p,S)) ∧ B ∈ Γ ∧ la_sat_l(S,A)⟫

noncomputable def markedFormula : Formula 1 5 :=
  .conj (inputs_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (rel jensenClass pickFormula (.bound 4) args)

theorem marked_closed : markedFormula.FreeClosed :=
  ⟨inputs_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
   rel_closed jensenClass _ pick_closed _ _ rfl
     (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))⟩

def Marked (R Γ B A S : M.Domain) : Prop :=
  Formula.satisfies (⟨fun i => [R,Γ,B,A,S].get i,fun _ => R⟩ : Env M 5) markedFormula

theorem marked_elementary {j : M.Domain → N.Domain} (el : Elementary j)
    (h : Marked (M := M) R Γ B A S) : Marked (M := N) (j R) (j Γ) (j B) (j A) (j S) := by
  let ρ : Env M 5 := ⟨fun i => [R,Γ,B,A,S].get i,fun _ => R⟩
  exact (Formula.closed_env_l markedFormula marked_closed (ρ := image_env_l j ρ)
    (η := ⟨fun i => [j R,j Γ,j B,j A,j S].get i,fun _ => j R⟩)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0)))))))).mp ((el _ marked_closed ρ).mp h)

include Z in
theorem marked_read {f : N.Domain → M.Domain} (cls : ClassMap jensenClass S f)
    {r t b a : N.Domain} (hr : f r = R) (ht : f t = Γ) (hb : f b = B) (ha : f a = A) :
    Marked (M := M) R Γ B A S ↔ Inputs (M := M) R Γ B A S ∧ SelectedSet ZN r t b a := by
  let ρ : Env M 5 := ⟨fun i => [R,Γ,B,A,S].get i,fun _ => R⟩
  let η : Env N 4 := ⟨fun i => [r,t,b,a].get i,fun _ => r⟩
  refine (Formula.satisfies_conj_iff ρ _ _).trans (and_congr
    (inputs_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ?_)
  exact (cls.rel_sat _ pick_closed (.bound 4) args ρ η rfl
    (Fin.cases hr.symm (Fin.cases ht.symm (Fin.cases hb.symm (Fin.cases ha.symm
      (fun i => i.elim0)))))).trans
    (selectedSet_sat_l ZN ZN.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3))

include Z in
theorem marked_inputs (h : Marked (M := M) R Γ B A S) : Inputs (M := M) R Γ B A S := by
  let ρ : Env M 5 := ⟨fun i => [R,Γ,B,A,S].get i,fun _ => R⟩
  exact (inputs_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((Formula.satisfies_conj_iff ρ _ _).mp h).1

variable (s : Seed (M := M) Γ R S)
local_alias "L" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z s.transitive

theorem marked_of_selected {b a : L.Domain} (hb : L.mem b (gamma Z s))
    (ha : SelectedSet W (s.real Z) (gamma Z s) b a) :
    Marked (M := M) R Γ b.val a.val S :=
  (marked_read Z W (jensen_class Z s.transitive) (r := s.real Z) (t := gamma Z s)
    (b := b) (a := a) rfl rfl rfl rfl).mpr ⟨⟨s,hb,a.property⟩,ha⟩

theorem selected_of_marked (h : Marked (M := M) R Γ B A S) :
    ∃ b a : L.Domain, b.val = B ∧ a.val = A ∧ L.mem b (gamma Z s) ∧
      SelectedSet W (s.real Z) (gamma Z s) b a := by
  obtain ⟨_,hb,ha⟩ := marked_inputs Z h
  let b : L.Domain := ⟨B,la_transitive_l S (ZF.models_kpi_l Z) s.transitive (s.contains_left Z) hb⟩
  let a : L.Domain := ⟨A,ha⟩
  exact ⟨b,a,rfl,rfl,hb,((marked_read Z W (jensen_class Z s.transitive) (r := s.real Z)
    (t := gamma Z s) (b := b) (a := a) rfl rfl rfl rfl).mp h).2⟩

include Z in
theorem marked_unique {A' S'} (h : Marked (M := M) R Γ B A S)
    (h' : Marked (M := M) R Γ B A' S') : A = A' := by
  have t : Seed (M := M) Γ R S := (marked_inputs Z h).1
  obtain rfl := t.unique Z (marked_inputs Z h').1
  obtain ⟨b,a,rfl,rfl,_,p⟩ := selected_of_marked Z t h
  obtain ⟨b',a',e,rfl,_,p'⟩ := selected_of_marked Z t h'
  obtain rfl : b' = b := Subtype.ext e
  exact congrArg Subtype.val (selected_unique _ p p')

section Aligned
variable (ZD : D.Models ZF) (e : FullMap M D) (f : FullMap N D)
  (ef : ∀ x, M.IsOrdinal x → ∃ y, N.IsOrdinal y ∧ e.map x = f.map y)
  (fe : ∀ y, N.IsOrdinal y → ∃ x, M.IsOrdinal x ∧ f.map y = e.map x)

include ZN ZD ef fe in
theorem common_class {T : N.Domain} (tr : M.TransitiveSet S) (eq : e.map S = f.map T) :
    ∃ g : L.Domain → N.Domain, ClassMap jensenClass T g ∧
      ∀ x, f.map (g x) = e.map x.val := by
  let K := ZF.models_kpi_l Z
  let K' := ZF.models_kpi_l ZN
  let U := ZF.models_kpi_l ZD
  have each (x : L.Domain) : ∃ y, La_d T y ∧ e.map x.val = f.map y :=
    relative_member K K' U e f ef eq x.property
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice each
  have val x := (hg x).2.symm
  refine ⟨g,⟨?_,?_,?_⟩,val⟩
  · intro x y xy
    exact Subtype.ext (e.inj ((hg x).2.trans ((congrArg f.map xy).trans (val y))))
  · intro x y
    rw [← f.mem,val x,e.full]
    constructor
    · rintro ⟨z,hz,ez⟩
      let b : L.Domain := ⟨z,la_transitive_l S K tr x.property hz⟩
      exact ⟨b,hz,f.inj ((val b).trans ez)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,(hg z).2⟩
  · intro y
    have iff : Member (M := N) jensenClass T y ↔ La_d T y := by
      simp only [Member,jensenClass,schema_eval,la_sat_l (ZF.modelsKP ZN)]
      rfl
    refine iff.trans ⟨?_,fun ⟨x,h⟩ => h ▸ (hg x).1⟩
    intro hy
    obtain ⟨z,hz,ez⟩ := relative_member K' K U f e fe eq.symm hy
    exact ⟨⟨z,hz⟩,f.inj ((val _).trans ez.symm)⟩

include Z ZN ZD ef fe in
theorem marked_transfer {r t : N.Domain}
    (rr : e.map R = f.map r) (gg : e.map Γ = f.map t)
    (pick : Marked (M := M) R Γ B A S) :
    ∃ b a T, Marked (M := N) r t b a T ∧ e.map B = f.map b ∧ e.map A = f.map a := by
  have s₀ : Seed (M := M) Γ R S := (marked_inputs Z pick).1
  obtain ⟨T,s₁⟩ := seed_exists ZN t r
  have eq : e.map S = f.map T := by
    obtain ⟨p,hp,tc⟩ := s₀
    obtain ⟨q,hq,tc'⟩ := s₁
    exact trace_seed_agreement Z ZN ZD e f gg rr hp tc hq tc'
  obtain ⟨b,a,rfl,rfl,hb,ha⟩ := selected_of_marked Z s₀ pick
  obtain ⟨g,cls,val⟩ := common_class Z ZN ZD e f ef fe s₀.transitive eq
  have bt := f.mem.mp (show D.mem (f.map (g b)) (f.map t) by
    rw [val,← gg]; exact e.mem.mpr hb)
  have at' : La_d T (g a) := by
    have h := (cls.range _).mpr ⟨a,rfl⟩
    simp only [Member,jensenClass,schema_eval,la_sat_l (ZF.modelsKP ZN)] at h
    exact h
  refine ⟨g b,g a,T,?_,(val b).symm,(val a).symm⟩
  have gr : g (s₀.real Z) = r := f.inj ((val _).trans rr)
  have gt : g (gamma Z s₀) = t := f.inj ((val _).trans gg)
  exact (marked_read ZN (la_model_zf_l S Z s₀.transitive) cls gr gt
    (b := b) (a := a) rfl rfl).mpr ⟨⟨s₁,bt,at'⟩,ha⟩

end Aligned

section Tower
variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN

variable {r t b d y : c.M.Domain}

theorem tower_marked (pick : Marked (M := c.M) r t b d y) :
    ∃ S', Marked (M := E) (a.i.map (a.j r)) (a.i.map (a.j t))
      (a.i.map (a.j b)) (a.i.map (a.j d)) S' := by
  have el : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  have ord (x) (hx : E.IsOrdinal x) : ∃ z, N.IsOrdinal z ∧ x = a.i.map z := by
    obtain ⟨p,op,px⟩ := ct_ordinals_l c.C c.omega c.woodin w.rank w.carrier w.order w.generic
      a.e.map a.e.inj a.e.full a.ground a.i.map a.i.inj a.i.full a.copy hx
    exact ⟨p,op,px.symm⟩
  obtain ⟨b',d',T',h,bb,dd⟩ := marked_transfer ZN ZE ZE a.i (FullMap.identity E)
    (fun x hx => ⟨_,(KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP ZE)
      a.i.map a.i.inj a.i.full).mp hx,rfl⟩) ord
    (r := a.i.map (a.j r)) (t := a.i.map (a.j t)) rfl rfl (marked_elementary el pick)
  change a.i.map (a.j b) = b' at bb
  change a.i.map (a.j d) = d' at dd
  exact ⟨T',bb.symm ▸ dd.symm ▸ h⟩

theorem matched_marked (pick : Marked (M := c.M) r t b d y)
    (m : Match c w a.e (a.i.map (a.j r)) (a.i.map (a.j t))) :
    ∃ b' d' T', Marked (M := Collapse.extension c m.h) m.RH m.ΓH b' d' T' ∧
      m.e.map (a.i.map (a.j b)) = m.f.map b' ∧ m.e.map (a.i.map (a.j d)) = m.f.map d' := by
  obtain ⟨_,h⟩ := tower_marked c w a pick
  let L₀ := Collapse.zf c m.h
  exact marked_transfer ZE L₀ m.model m.e m.f
    (compare_ordinals Z O w.generic L₀ a.e a.ground m.l m.e m.f m.commute)
    (compare_ordinals Z (Levy.poset Z m.h.levy) m.h.generic ZE m.l m.checked a.e m.f m.e
      (fun α ho => (m.commute α ho).symm)) m.reals m.collections h

end Tower

end UltimateL.Intro.WeakCollapse
