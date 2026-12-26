import UltimateL_TreeComplement
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureRepresentationAgreement

/-! Two independently constructed signed pairs have the same readings
on all reals in any covered extension, including new reals, even when
the tree alphabets differ. This keeps the actual witness set fixed as
the small probe varies. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
/-- Ground agreement and coverage suffice; the steps do not identify
either pair's trees or branch witnesses. -/
theorem steel_signed_pairs_cohere {N : Structure.{v}} (ZN : N.Models ZF)
    (e : FullMap M N) {w R A H Y F T S H' Y' F' T' S' : M.Domain}
    (one : GroundPair Z w R A H Y F T S) (two : GroundPair Z w R A H' Y' F' T' S')
    (a : Cr_tree_total_d ZN (fun i => [e.map w,e.map Y,e.map F,e.map T,e.map S].get i))
    (b : Cr_tree_total_d ZN (fun i => [e.map w,e.map Y',e.map F',e.map T',e.map S'].get i)) :
    ∀ x,
      let J := kp_pair_l (ZF.modelsKP ZN)
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map T) x ↔
        Tp_projection_d J (e.map w) (e.map w) (e.map Y') (e.map F') (e.map T') x) ∧
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S) x ↔
        Tp_projection_d J (e.map w) (e.map w) (e.map Y') (e.map F') (e.map S') x) := by
  obtain ⟨real,py,fy,tt,ts,ad⟩ := one
  obtain ⟨_,py',fy',tt',ts',bd⟩ := two
  have hw := real.1
  have em := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  have dc := ZFC.dc_l I C hw
  have sneg x fx := ((ad x fx).2).trans (not_congr ((ad x fx).1).symm)
  have sneg' x fx := ((bd x fx).2).trans (not_congr ((bd x fx).1).symm)
  have double {p q : Prop} (law : q ↔ ¬ p) : p ↔ ¬ q :=
    ⟨fun hp hq => law.mp hq hp,fun hn => Classical.byContradiction fun np => hn (law.mpr np)⟩
  have pos := rq_projection_equal_image_l Z ZN e.map e.inj e.full hw em dc
    py py py' py' fy fy fy' fy' tt ts tt' ts'
    (fun x fx => ((ad x fx).1).trans ((bd x fx).1).symm) sneg sneg' a b
  have neg := rq_projection_equal_image_l Z ZN e.map e.inj e.full hw em dc
    py py py' py' fy fy fy' fy' ts tt ts' tt'
    (fun x fx => ((ad x fx).2).trans ((bd x fx).2).symm)
    (fun x fx => double (sneg x fx)) (fun x fx => double (sneg' x fx))
    (fun x fx => (a x fx).symm) (fun x fx => (b x fx).symm)
  exact fun x => ⟨pos x,neg x⟩

variable {w R A H Y F T S H' Y' F' T' S' P U : M.Domain}
variable (O : Cond_order_d M P U P) {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include C O g in
/-- A fixed absolutely complementary pair inherits the literal two-sign
truth of the pair constructed for the particular small poset, inside the
exact same generic extension and on the same checked inputs. -/
theorem steel_uniform_pair_inherits_probe_read (e : FullMap M E)
    (ground : ∀ x, Gval_d M P U P G x (e.map x))
    (uniform : GroundPair Z w R A H Y F T S) (probe : GroundPair Z w R A H' Y' F' T' S')
    (complement : QComplements (M:=M) P U w Y F T S)
    (cover : Cr_force_cover_d (M:=M) P U w Y' F' T' S')
    {truth : E.Domain → Prop}
    (read : ∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y') (e.map F') (e.map T') x ↔ truth x) ∧
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y') (e.map F') (e.map S') x ↔ ¬ truth x)) :
    ∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map T) x ↔ truth x) ∧
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S) x ↔ ¬ truth x) := by
  have cov := force_cover_of_complement Z O ((qComplements_iff P U w Y F T S).mp complement)
  have same := steel_signed_pairs_cohere C ZE e uniform probe
    (cov.truth_l C O g e.map ground) (cover.truth_l C O g e.map ground)
  intro x fx
  exact ⟨(same x).1.trans (read x fx).1,(same x).2.trans (read x fx).2⟩

#print axioms steel_signed_pairs_cohere
#print axioms steel_uniform_pair_inherits_probe_read
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
