import UltimateL_TdHitTree
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallRangeFiber

/-!
# Simultaneous measure-one comparisons

Every internal map into Baire space is constant on a large set, by
taking one large fiber for each coordinate and meeting this countable
family. Hence an internal family of large sets indexed by all reals also
has a large lower bound. In particular no bound on the continuum is needed.
-/

namespace UltimateL.Sealing.Measure.BaseHit

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

set_predicate FixedDigit / fixedDigit_m (f i E) in M :=
  ⟪∃ c, ∀ a ∈ E, ∀ y, rd_entry0_sat_l(a,y,f) → rd_entry0_sat_l(i,c,y)⟫

set_predicate Miss / miss_m (T a y) in M :=
  ⟪(∃ z B, rd_entry0_sat_l(z,B,T) ∧ a ∉ B) →
    ∃ B, rd_entry0_sat_l(y,B,T) ∧ a ∉ B⟫

/-- All comparisons at one adjacent pair of labels along a given real. -/
set_predicate Test / test_m (J t p l r y a) in M :=
  ⟪∀ F, rd_entry0_sat_l(y,F,J) → t ⊆ y → ∀ f h,
    rd_entry0_sat_l(l,f,F) → rd_entry0_sat_l(r,h,F) → Lower(p,f,h,a)⟫

set_predicate TestSet / testSet_m (J t p l r y E) in M :=
  ⟪∀ a ∈ E, Test(J,t,p,l,r,y,a)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R κ X μ : M.Domain}

/-- Apply small-range constancy to each coordinate, with all choices in `M`. -/
theorem real_fiber (real : Baire_d I w R)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (u : FilterZF.Maximal_d (ℳ := M) X μ) (c : CompleteOn (M := M) κ μ)
    {f : M.Domain} (ff : Fn0_d (M := M) X R f) :
    ∃ y B, M.mem y R ∧ M.mem B μ ∧
      ∀ a, M.mem a B → Rd_entry_d (M := M) a y f := by
  let kp := ZF.modelsKP Z
  have fy y (hy : M.mem y R) := fn0_of_function_l kp ((real.2 y).mp hy)
  obtain ⟨idw, hw⟩ := ZF.exists_identityBijection Z I w
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => w⟩
  let φ : BinarySchema 1 := {code := closedₛ (fixedDigit_m (.bound 2) (.bound 1) .newest)}
  have read i E : φ.denote ρ i E ↔ FixedDigit (M := M) f i E := by
    exact fixedDigit_sat_l Z.1 ((ρ.push i).push E) (.bound 2) (.bound 1) .newest
  obtain ⟨H,fh,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := μ) (by
    intro i hi
    obtainₛ (point) g,fg,eg :=
      ⟪a ∈ X ↦ b ∈ w | ∃ y, rd_entry0_sat_l(a,y,f) ∧ rd_entry0_sat_l(i,b,y)⟫ using I
    case value =>
      intro a ha
      obtain ⟨y,hy,ay⟩ := ff.2.1 a ha
      obtain ⟨b,hb,ib⟩ := (fy y hy).2.1 i hi
      refine ⟨b,hb,⟨y,ay,ib⟩,?_⟩
      rintro b' ⟨y',ay',ib'⟩
      have eq := unique_edge ff ay' ay
      subst y'
      exact unique_edge (fy y hy) ib ib'
    obtain ⟨b,E,_,hE,fiber,_⟩ := nm_small_fiber_l Z u
      (c.toEdComplete Z ok u.1) wk hw.1 (fn0_of_function_l kp fg)
    refine ⟨E,hE,(read i E).mpr ⟨b,?_⟩⟩
    intro a ha y ay
    obtain ⟨_,z,az,ib⟩ := (eg a b).mp ((fiber a).mp ha).2
    exact (unique_edge ff az ay) ▸ ib)
  have cw := c.restrict Z (ok.transitive.memberSubset wk) u.1.2.1
  obtain ⟨B,hB,sub⟩ := cw H (fn0_of_function_l kp fh)
  obtain ⟨a₀,ha₀⟩ := u.2.1 B hB
  obtain ⟨y,hy,ay⟩ := ff.2.1 a₀ (u.1.1 B hB a₀ ha₀)
  refine ⟨y,B,hy,hB,?_⟩
  intro a ha
  obtain ⟨z,hz,az⟩ := ff.2.1 a (u.1.1 B hB a ha)
  have eq : z = y := by
    refine Fn0_d.ext_l Z.1 (fy z hz) (fy y hy) ?_
    intro i hi
    obtain ⟨E,_,iE⟩ := fh.2.2 i hi
    obtain ⟨b,hb⟩ := (read i E).mp (sel i E iE)
    exact ⟨b,hb a (sub i E iE a ha) z az,hb a₀ (sub i E iE a₀ ha₀) y ay⟩
  exact eq ▸ az

/-- For each point omitted by at least one row, select a real indexing
an omitting row. A constant fiber and that row have a large intersection. -/
theorem complete_reals (real : Baire_d I w R)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (u : FilterZF.Maximal_d (ℳ := M) X μ) (c : CompleteOn (M := M) κ μ) :
    CompleteOn (M := M) R μ := by
  intro T ft
  by_cases nonempty : ∃ y, M.mem y R
  · obtain ⟨y₀,hy₀⟩ := nonempty
    let ρ : Env M 1 := ⟨fun _ => T, fun _ => w⟩
    let φ : BinarySchema 1 := {code := closedₛ (miss_m (.bound 2) (.bound 1) .newest)}
    have read a y : φ.denote ρ a y ↔ Miss (M := M) T a y := by
      exact miss_sat_l Z.1 ((ρ.push a).push y) (.bound 2) (.bound 1) .newest
    obtain ⟨f,ff,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X := X) (Y := R) (by
      intro a _
      by_cases bad : ∃ z B, Rd_entry_d (M := M) z B T ∧ ¬ M.mem a B
      · obtain ⟨z,B,e,no⟩ := bad
        exact ⟨z,(ft.bound_l e).1,(read _ _).mpr fun _ => ⟨B,e,no⟩⟩
      · exact ⟨y₀,hy₀,(read _ _).mpr fun h => (bad h).elim⟩)
    obtain ⟨y,B,hy,hB,fiber⟩ := real_fiber C real ok wk u c
      (fn0_of_function_l (ZF.modelsKP Z) ff)
    obtain ⟨E,hE,yE⟩ := ft.2.1 y hy
    obtain ⟨D,hD,db,de⟩ := u.1.2.2.2 B E hB hE
    refine ⟨D,hD,?_⟩
    intro z V zV a ha
    apply Classical.byContradiction
    intro no
    obtain ⟨V',yV',neg⟩ := (read a y).mp (law a y (fiber a (db a ha))) ⟨z,V,zV,no⟩
    exact neg ((unique_edge ft yE yV') ▸ de a ha)
  · exact ⟨X,u.1.2.1,fun y _ e => (nonempty ⟨y,(ft.bound_l e).1⟩).elim⟩

/-- A single large set works for all bad reals extending the new prefix. -/
theorem simultaneous (real : Baire_d I w R) (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    {A B Y J t l r : M.Domain} {d : RQNodeData (M := M) w R A κ}
    (fj : Fn0_d (M := M) B Y J)
    (law : ∀ y F, Rd_entry_d (M := M) y F J → Witness (M := M) w d.X d.Q d.p d.G y F)
    (hl : M.mem l w) (hr : M.mem r w) (rm : Rd_entry_d (M := M) r μ d.G)
    (step : ∀ y, M.MemberSubset t y → Step (M := M) d.Q y l r) :
    ∃ E, M.mem E μ ∧ ∀ a, M.mem a E → ∀ y, M.mem y R →
      Test (M := M) J t d.p l r y a := by
  let idx : NodeIndex (M := M) w := ⟨r,hr⟩
  have eq : μ = d.measures idx := unique_edge d.measureGraph rm (d.measureRows idx)
  subst μ
  obtain ⟨u,c⟩ := d.good idx
  let ρ : Env M 5 := ⟨fun i => [J,t,d.p,l,r].get i, fun _ => w⟩
  let φ : BinarySchema 5 := {code := closedₛ
    (testSet_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)}
  have read y E : φ.denote ρ y E ↔ TestSet (M := M) J t d.p l r y E := by
    exact testSet_sat_l Z.1 ((ρ.push y).push E)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
  obtain ⟨T,ft,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := R) (Y := d.measures idx) (by
    intro y _
    by_cases need : M.mem y B ∧ M.MemberSubset t y
    · obtain ⟨F,_,yF⟩ := fj.2.1 y need.1
      obtain ⟨_,_,_,ff,_,drop⟩ := law y F yF
      obtain ⟨f,_,lf⟩ := ff.2.1 l hl
      obtain ⟨h,_,rh⟩ := ff.2.1 r hr
      obtain ⟨E,hE,lower⟩ := drop l hl r hr (step y need.2) f h _ lf rh rm
      refine ⟨E,hE,(read y E).mpr ?_⟩
      intro a ha F' yF' _ f' h' lf' rh'
      have eF := unique_edge fj yF' yF
      subst F'
      have ef := unique_edge ff lf' lf
      have eh := unique_edge ff rh' rh
      subst f' h'
      exact lower a ha
    · exact ⟨d.X,u.1.2.1,(read _ _).mpr fun _ _ _ e ty =>
        (need ⟨(fj.bound_l e).1,ty⟩).elim⟩)
  obtain ⟨E,hE,sub⟩ := complete_reals C real ok wk u c T (fn0_of_function_l (ZF.modelsKP Z) ft)
  refine ⟨E,hE,?_⟩
  intro a ha y hy
  obtain ⟨V,_,yV⟩ := ft.2.2 y hy
  exact (read y V).mp (sel y V yV) a (sub y V yV a ha)

end UltimateL.Sealing.Measure.BaseHit
