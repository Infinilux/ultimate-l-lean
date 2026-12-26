import UltimateL_WoodinGHRealCollection
import UltimateL_WoodinGHRealTableFusion
import UltimateL_WoodinGHLowDefinition

/-! In the actual L(A,R), collecting a real-indexed family of witness
sets yields a single real-set oracle. This gives the genuine universal
real-quantifier closure needed to certify soundness of local scale trees,
without assuming a scale, witness reflection or choice of one set of
reals per real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def collectedRow : Rt_form_m 4 :=
  .existsR (.conj (kc_rt_rename_m ghTablePair (fun i => [2,1,3,4,0].get i)) (.holds 0))

private theorem collected_row_exact {w R f g H d z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (dr : M.mem d R) (zr : M.mem z R) :
    Rt_truth_d H R collectedRow (fun i => [z,d,f,g].get i) ↔
      ∃ c, M.mem c R ∧ GhCodePair w f g d z c ∧ M.mem c H := by
  unfold collectedRow
  refine exists_congr fun c => and_congr_right fun cr => ?_
  let s : Fin 5 → M.Domain := Fin.cases c (fun i => [z,d,f,g].get i)
  let a : Fin 5 → Fin 5 := fun i => [2,1,3,4,0].get i
  have e : s ∘ a = fun i => [d,z,f,g,c].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
  change (Rt_truth_d H R (kc_rt_rename_m ghTablePair a) s ∧ M.mem c H) ↔ _
  exact and_congr ((kc_rt_rename_truth_l ghTablePair a H R s).trans
    ((Iff.of_eq (congrArg (Rt_truth_d H R ghTablePair) e)).trans
      (gh_table_pair Z real idx dr zr cr))) Iff.rfl

private noncomputable def collectedMatrix (φ : Rt_form_m 5) : Rt_form_m 4 :=
  .forallR (.existsR (gh_rt_decode_m collectedRow φ Fin.succ (fun i => [0,4,5].get i)))

set_option maxHeartbeats 6500000 in
private theorem collected_decoded_exact {w R f g H D d y z x : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (dr : M.mem d R) (yr : M.mem y R) (zr : M.mem z R) (xr : M.mem x R)
    (row : ∀ t, M.mem t R → (M.mem t D ↔
      ∃ c, M.mem c R ∧ GhCodePair w f g d t c ∧ M.mem c H)) (φ : Rt_form_m 5) :
    Rt_truth_d H R (gh_rt_decode_m collectedRow φ Fin.succ (fun i => [0,4,5].get i))
      (Fin.cases d (Fin.cases y (fun i => [z,x,f,g].get i))) ↔
      Rt_truth_d D R φ (fun i => [y,z,x,f,g].get i) := by
  let s : Fin 6 → M.Domain := Fin.cases d (Fin.cases y (fun i => [z,x,f,g].get i))
  let p : Fin 3 → Fin 6 := fun i => [0,4,5].get i
  have ep : s ∘ p = fun i => [d,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have ea : s ∘ Fin.succ = fun i : Fin 5 => [y,z,x,f,g].get i :=
    funext (Fin.cases rfl (fun _ => rfl))
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have sr : ∀ i : Fin 5, M.mem (s (Fin.succ i)) R := by
    change ∀ i, M.mem ((s ∘ Fin.succ) i) R
    rw [ea]
    exact Fin.cases yr (Fin.cases zr (Fin.cases xr (Fin.cases fr (Fin.cases gr (fun i => i.elim0)))))
  have read t (tr : M.mem t R) : M.mem t D ↔
      Rt_truth_d H R collectedRow (Fin.cases t (s ∘ p)) := by
    have h := (row t tr).trans (collected_row_exact Z real idx dr tr).symm
    have e : Fin.cases t (s ∘ p) = fun i : Fin 4 => [t,d,f,g].get i := by
      rw [ep]
      exact funext (Fin.cases rfl (fun _ => rfl))
    exact h.trans (Iff.of_eq (congrArg (Rt_truth_d H R collectedRow) e.symm))
  have sem := gh_rt_decode_truth (k:=3) (n:=5) (m:=6) (D:=H) (E:=D) (R:=R)
    collectedRow φ Fin.succ p s read sr
  change Rt_truth_d H R (gh_rt_decode_m collectedRow φ Fin.succ p) s ↔ _
  exact sem.trans (Iff.of_eq (congrArg (Rt_truth_d D R φ) ea))

private def collectSlots : Fin 5 → Term 7 :=
  fun i => [.bound 1,.bound 3,.bound 4,.bound 5,.bound 6].get i

private noncomputable def collectBody (φ : Rt_form_m 5) : Formula 1 7 :=
  .conj (Formula.subset .newest (.bound 2)) (rt_lower_m φ .newest (.bound 2) collectSlots)

private theorem collectClosed (φ : Rt_form_m 5) : (collectBody φ).FreeClosed :=
  ⟨(Formula.subset_freeClosed_iff (.newest : Term 7) (.bound 2)).mpr ⟨rfl,rfl⟩,
    rt_lower_closed_l φ .newest (.bound 2) collectSlots rfl rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))⟩

private noncomputable def collectSchema (φ : Rt_form_m 5) : BinarySchema 5 :=
  ⟨closedₛ[collectClosed φ] collectBody φ⟩

include Z in
private theorem collect_schema_exact {R z x f g : M.Domain} (φ : Rt_form_m 5) (y D : M.Domain) :
    (collectSchema φ).denote (⟨fun i => [R,z,x,f,g].get i,fun _ => R⟩ : Env M 5) y D ↔
      M.MemberSubset D R ∧ Rt_truth_d D R φ (fun i => [y,z,x,f,g].get i) := by
  let ρ : Env M 5 := ⟨fun i => [R,z,x,f,g].get i,fun _ => R⟩
  simp only [collectSchema,schema_eval,collectBody,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,
    rt_lower_sat_l Z.1]
  have e : (fun i => (collectSlots i).eval ((ρ.push y).push D)) = fun i => [y,z,x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
  exact and_congr Iff.rfl (Iff.of_eq (congrArg (Rt_truth_d D R φ) e))

set_option maxHeartbeats 1800000 in
/-- The fixed real-only matrix for universal real quantification of
an existential set-of-reals witness. All rows are packed in ONE
set of reals H; the matrix quantifies only real names of rows. The
existence side is the checked real-indexed collection in L(A,R). -/
theorem gh_steel_sigma21_collect_forall {w R A S x f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (sub : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (xr : M.mem x R) (φ : Rt_form_m 5) :
    GhSigma21 (M:=M) R x f g (fun z => ∀ y, M.mem y R →
      ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R φ (fun i => [y,z,x,f,g].get i)) := by
  refine ⟨collectedMatrix φ,?_⟩
  intro z zr
  constructor
  · intro total
    let ρ : Env M 5 := ⟨fun i => [R,z,x,f,g].get i,fun _ => R⟩
    obtain ⟨G,fn,safe,cover⟩ := gh_real_collection Z real sub seed all (collectSchema φ) ρ
      (fun y yr => (total y yr).imp fun D pass => (collect_schema_exact Z φ y D).mpr pass)
    obtainₛ H,hr := ⟪c ∈ R | ∃ d ∈ R, ∃ D, rd_entry0_sat_l(d,D,G) ∧
      ∃ t ∈ D, GhCodePair(w,f,g,d,t,c)⟫ using J
    have hR : M.MemberSubset H R := fun c hc => ((hr c).mp hc).1
    refine ⟨H,hR,?_⟩
    intro y yr
    obtain ⟨d,dr,D,dD,pass⟩ := cover y yr
    have hD := (collect_schema_exact Z φ y D).mp pass
    refine ⟨d,dr,(collected_decoded_exact Z real idx dr yr zr xr (D:=D) (H:=H) (fun t tr => ?_) φ).mpr hD.2⟩
    constructor
    · intro tD
      obtain ⟨c,cp⟩ := gh_codePair_exists Z real.1 idx
        (fn0_of_function_l K ((real.2 d).mp dr)) (fn0_of_function_l K ((real.2 t).mp tr))
      have cr := (real.2 c).mpr (fn0_function_l K cp.1)
      exact ⟨c,cr,cp,(hr c).mpr ⟨cr,d,dr,D,dD,t,tD,cp⟩⟩
    · rintro ⟨c,cr,cp,hc⟩
      obtain ⟨_,d',d'r,D',d'D',t',t'D',cp'⟩ := (hr c).mp hc
      obtain ⟨y',y'r,pr'⟩ := safe d' D' d'D'
      have t'r := ((collect_schema_exact Z φ y' D').mp pr').1 t' t'D'
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx
        (fn0_of_function_l K ((real.2 d).mp dr)) (fn0_of_function_l K ((real.2 t).mp tr))
        (fn0_of_function_l K ((real.2 d').mp d'r)) (fn0_of_function_l K ((real.2 t').mp t'r)) cp cp'
      exact (fn d D' D d'D' dD) ▸ t'D'
  · rintro ⟨H,hR,hit⟩
    intro y yr
    obtain ⟨d,dr,pass⟩ := hit y yr
    obtainₛ D,law := ⟪t ∈ R | ∃ c ∈ H, GhCodePair(w,f,g,d,t,c)⟫ using J
    have ds : M.MemberSubset D R := fun t ht => ((law t).mp ht).1
    have row t (tr : M.mem t R) : M.mem t D ↔
        ∃ c, M.mem c R ∧ GhCodePair w f g d t c ∧ M.mem c H := by
      exact (law t).trans ⟨fun ⟨_,c,ch,cp⟩ => ⟨c,hR c ch,cp,ch⟩,
        fun ⟨c,_,cp,ch⟩ => ⟨tr,c,ch,cp⟩⟩
    exact ⟨D,ds,(collected_decoded_exact Z real idx dr yr zr xr row φ).mp pass⟩

#print axioms gh_steel_sigma21_collect_forall
end UltimateL.Intro.RankMarker
