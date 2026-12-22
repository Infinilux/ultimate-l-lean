import UltimateL_WoodinGHNameSupport

/-! A single HC formula for the real section of a named witness.
The bounded isomorphism tests quantify over genuine internal countable
sets. No predicate for name validity or for satisfaction is added. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem gh_hc_trans {ω : M.Domain} (x) (hx : Kh_counted_d ω x) (y) (hy : M.mem y x) :
    Kh_counted_d ω y := by
  obtain ⟨T,h,tr,xt,rest⟩ := hx
  exact ⟨T,h,tr,tr x xt y hy,rest⟩

/-- Free variables in order: x, b, ω, z, f, g. -/
noncomputable def ghRootHC : Kh_form_m 6 :=
  .existsE (.existsE (.existsE (Kh_form_m.of_formula_l
    (kc_iso_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 4)
      (.bound 2) (.bound 1) .newest (.bound 3))
    (kc_iso_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl))))

include Z in
theorem gh_root_hc_truth {ω z f g b x : M.Domain} (E : M.Domain)
    (hw : M.IsOmega ω) (hz : M.mem z ω) (hf : Fn0_d ω ω f) (hg : Fn0_d ω ω g)
    (hb : Fn0_d ω ω b) (hx : Kh_counted_d ω x) :
    Kh_truth_d E (Kh_counted_d ω) ghRootHC (fun i => [x,b,ω,z,f,g].get i) ↔
      Kh_name_d ω z f g b x := by
  obtain ⟨wh,sm⟩ := gh_counted_omega_reals Z hw
  let v : Fin 6 → M.Domain := fun i => [x,b,ω,z,f,g].get i
  have own : ∀ i, Kh_counted_d ω (v i) :=
    Fin.cases hx (Fin.cases (sm b hb) (Fin.cases wh (Fin.cases (gh_hc_trans _ wh _ hz)
      (Fin.cases (sm f hf) (Fin.cases (sm g hg) (fun i => i.elim0))))))
  let ψ := kc_iso_m (.bound (5 : Fin 9)) (.bound 6) (.bound 7) (.bound 8) (.bound 4)
    (.bound 2) (.bound 1) .newest (.bound 3)
  have cl : ψ.FreeClosed := kc_iso_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have read (D Y F) (hd : Kh_counted_d ω D) (hy : Kh_counted_d ω Y) (hF : Kh_counted_d ω F) :
      Kh_truth_d E (Kh_counted_d ω) (Kh_form_m.of_formula_l ψ cl)
        (Fin.cases F (Fin.cases Y (Fin.cases D v))) ↔ Kc_iso_d ω z f g b D Y F x :=
    (kh_delta0_truth_l Z.1 E gh_hc_trans ψ cl (kc_iso_delta_l ..) _
      (Fin.cases hF (Fin.cases hy (Fin.cases hd own))) wh).trans
      (kc_iso_sat_l Z.1 ⟨Fin.cases F (Fin.cases Y (Fin.cases D v)),fun _ => ω⟩
        (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 4) (.bound 2) (.bound 1) .newest (.bound 3))
  constructor
  · rintro ⟨D,hd,Y,hy,F,hF,hit⟩
    exact ⟨D,Y,F,(read D Y F hd hy hF).mp hit⟩
  · rintro ⟨D,Y,F,iso⟩
    obtain ⟨hd,hy,hF,_⟩ := gh_iso_support Z hw iso
    exact ⟨D,hd,Y,hy,F,hF,(read D Y F hd hy hF).mpr iso⟩

def ghNamedArgs {n} (ω z f g : M.Domain) (v : Fin n → M.Domain) : Fin (n+4) → M.Domain :=
  Fin.cases ω (Fin.cases z (Fin.cases f (Fin.cases g v)))

/-- The leading variable b is the proposed real name. -/
noncomputable def ghNamedHC {n} (φ : Kh_form_m (n+1)) : Kh_form_m (n+5) :=
  .existsE (.conj (kh_rename_m ghRootHC (fun i => [0,1,2,3,4,5].get i))
    (kh_rename_m φ (Fin.cases 0 (fun i => i.succ.succ.succ.succ.succ.succ))))

include Z in
theorem gh_named_hc_iff {ω z f g b R E : M.Domain}
    (real : Baire_d J ω R) (hz : M.mem z ω) (idx : Kc_index_d J ω f g)
    (br : M.mem b R) {n : Nat} (φ : Kh_form_m (n+1)) (v : Fin n → M.Domain) :
    GhNamedSection (M := M) ω z f g R E φ v b ↔
      Kh_truth_d E (Kh_counted_d ω) (ghNamedHC φ) (Fin.cases b (ghNamedArgs ω z f g v)) := by
  let u : Fin (n+5) → M.Domain := Fin.cases b (ghNamedArgs (M := M) ω z f g v)
  have row (x) : (Fin.cases x u : Fin (n+6) → M.Domain) ∘ (fun i : Fin 6 => [0,1,2,3,4,5].get i) =
      (fun i => [x,b,ω,z,f,g].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))
  have child (x) : (Fin.cases x u : Fin (n+6) → M.Domain) ∘ (Fin.cases 0 (fun i : Fin n => i.succ.succ.succ.succ.succ.succ) : Fin (n+1) → Fin (n+6)) =
      Fin.cases x v := funext (Fin.cases rfl (fun _ => rfl))
  have bf := fn0_of_function_l (ZF.modelsKP Z) ((real.2 b).mp br)
  unfold GhNamedSection
  rw [and_iff_right br]
  change _ ↔ Kh_truth_d E (Kh_counted_d ω) (ghNamedHC φ) u
  simp only [ghNamedHC,Kh_truth_d,kh_rename_truth_l,row,child]
  refine exists_congr fun x => ?_
  constructor
  · rintro ⟨h,t⟩
    have hx : Kh_counted_d ω x := by
      obtain ⟨_,_,_,iso⟩ := h
      exact (gh_iso_support Z real.1 iso).2.2.2
    exact ⟨hx,(gh_root_hc_truth Z E real.1 hz idx.fst idx.snd bf hx).mpr h,t⟩
  · rintro ⟨hx,h,t⟩
    exact ⟨(gh_root_hc_truth Z E real.1 hz idx.fst idx.snd bf hx).mp h,t⟩

#print axioms gh_root_hc_truth
#print axioms gh_named_hc_iff
end UltimateL.Intro.RankMarker
