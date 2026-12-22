import UltimateL_WoodinOrdinaryContinuation
import UltimateL_WoodinPersistentOrdinaryPair
import UltimateL_WoodinWilsonLiftedCover

/-! A covering pair persistent in full continuations yields the actual
Wilson small forcing cover, including all new reals in each probe. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem forced_cover_of_all {P U w Q F T S : M.Domain}
    (count : ∃ enum : Nat → M.Domain, Function.Surjective enum) (O : Cond_order_d M P U P)
    (sem : ∀ (G : M.Domain → Prop) (g : Generic_d M P U P G),
      let E := extension_l M Z P U P G
      ∀ k : FullMap M E, (∀ x, Gval_d M P U P G x (k.map x)) →
        Cr_tree_total_d (preserves_zf_l O Z g) (fun n => [k.map w,k.map Q,k.map F,k.map T,k.map S].get n)) :
    Cr_force_cover_d (M := M) P U w Q F T S := by
  intro p hp _
  let fields : Fin 5 → M.Domain := fun n => [w,Q,F,T,S].get n
  obtain ⟨τ,ck⟩ := Classical.axiomOfChoice (fun n => (zf_check_l M Z hp (fields n)).imp fun _ h => h.1)
  have names n := check_name_l M (check_range_l M Z) hp (ck n)
  refine ⟨τ,ck,forces_countable C O count cr_tree_total_m cr_tree_total_m_freeClosed τ names hp ?_⟩
  intro G g gp η values
  obtain ⟨k,checks,full,inj⟩ := check_map_l O Z g gp
  have kg x := (gval_check_map_l O Z g gp k checks x (k x)).mpr rfl
  have cov := sem G g ⟨k,inj,full⟩ kg
  have same n : η.bound n = k (fields n) := qval_unique_l (values n) (checks _ _ (ck n))
  have eq : η.bound = fun n => [k w,k Q,k F,k T,k S].get n :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun n => n.elim0))))))
  exact (cr_tree_total_sat_l (preserves_zf_l O Z g) η).mpr (eq.symm ▸ cov)

variable {w α β δ Ka Pa Ua Kb Pb Ub K P U Ω Q F : M.Domain}
    (lo : Levy Z w α Ka Pa Ua) (mid : Levy Z w β Kb Pb Ub) (hi : Levy Z w δ K P U)
    {G : M.Domain → Prop}
local_alias "L" => (fun p => M.mem p Pa ∧ G p)
local_alias "H" => (fun p => M.mem p Pb ∧ G p)
local_alias "D" => extension_l M Z Pa Ua Pa L
local_alias "N" => extension_l M Z Pb Ub Pb H
local_alias "E" => extension_l M Z P U P G
variable (h : Generic_d M Pb Ub Pb H)
local_alias "ZN" => preserves_zf_l (Levy.poset Z mid) Z h
local_alias "CN" => preserves_zfc_l (Levy.poset Z mid) C h
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable (ja : FullMap M D) (jb : FullMap M N) (jbg : ∀ t, Gval_d M Pb Ub Pb H t (jb.map t))
variable (m : FullMap D N) (mfix : ∀ t, m.map (ja.map t) = jb.map t)
    (keep : ∀ x τ, Qval_d M Pa Ua Pa L τ x → Qval_d M Pb Ub Pb H τ (m.map x))

include jbg mfix keep in
/-- Raises the very same numbered lower trees to the persistent cut.
For every forcing smaller than δ there, this pair forces totality as
an internal forcing assertion, not only in the given full collapse. -/
theorem wilson_cover_of_persistence
    (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    (hw : M.IsOmega w) (wd : M.mem w δ) (bd : M.mem β δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {T S : D.Domain} (pair : M.IsCartesianProduct I Q w Ω) (words : Fseq_space_d I w Q F)
    (tr : Tree_d (jb.map F) (m.map T)) (ts : Tree_d (jb.map F) (m.map S))
    (persist : PersistentCover C hi ja (Q := Q) (F := F) Pb T S) :
    WilsonCoverBelow J (jb.map δ) (jb.map w) (jb.map Q) (jb.map F) (m.map T) (m.map S) := by
  intro V B sz O
  obtain ⟨en,onto⟩ := count
  have countN := extension_countable_l (B := Pb) (R := Ub) (z := Pb) (G := H) Z en onto
  have hwN := image_omega_kp_l jb.map jb.inj jb.full Z (ZF.modelsKP ZN) hw
  have qN := image_product_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) jb.map jb.inj jb.full pair
  have wN := image_fseq_l Z ZN jb.map jb.inj jb.full hw hwN words
  apply forced_cover_of_all CN countN O
  intro K g Cut k kg
  let ZC := preserves_zf_l O ZN g
  let CC := preserves_zfc_l O CN g
  obtain ⟨U',gen,ag,f,val⟩ := small_extension_into_full_continuation C mid hi h jb jbg O g
    ⟨en,onto⟩ hw bd wd reg sl sz
  let W := preserves_zf_l (Levy.poset Z hi) Z gen
  have agree p (hb : M.mem p Pb) : G p ↔ U' p :=
    ⟨fun gp => ((ag p).mp ⟨hb,gp⟩).2,fun up => ((ag p).mpr ⟨hb,up⟩).2⟩
  obtain ⟨k',read,_,total⟩ := persist U' gen agree
  have eq (y : D.Domain) : f.map (k.map (m.map y)) = k'.map y := by
    obtain ⟨τ,_,q⟩ := value_name_l y
    exact qval_unique_l (val _ _ τ (keep y τ q) (kg (m.map y))) (read y τ q)
  have ground z : f.map (k.map (jb.map z)) = k'.map (ja.map z) := mfix z ▸ eq (ja.map z)
  have lifted : Cr_tree_total_d W (fun n => [f.map (k.map (jb.map w)),f.map (k.map (jb.map Q)),
      f.map (k.map (jb.map F)),f.map (k.map (m.map T)),f.map (k.map (m.map S))].get n) := by
    rw [ground w,ground Q,ground F,eq T,eq S]
    exact total
  have hwC := image_omega_kp_l k.map k.inj k.full ZN (ZF.modelsKP ZC) hwN
  exact lifted.reflect_l CC W f.map f.inj f.full hwC
    (image_omega_kp_l f.map f.inj f.full ZC (ZF.modelsKP W) hwC)
    (image_product_l k.map k.inj k.full qN) (image_fseq_l ZN ZC k.map k.inj k.full hwN hwC wN)
    (image_tree_l k.map k.inj k.full tr) (image_tree_l k.map k.inj k.full ts)

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
