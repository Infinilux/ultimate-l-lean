import UltimateL_WoodinGHNormLiteralMap
import UltimateL_WoodinGHNormMainCheck

/-! Two disjoint actual real lanes. The continuous pullback acts
only on lane f. Lane g holds the same arithmetic oracle before and
after the pullback and is never part of the minimized degree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- No unmarked bits are allowed; extensional equality of packed
oracles determines the main lane for a common arithmetic oracle. -/
def GhNormTwoLanes (w R f g H A O : M.Domain) : Prop :=
  ∀ c, M.mem c O ↔ M.mem c R ∧
    ((∃ h, M.mem h H ∧ GhCodePair w f g h f c) ∨ (∃ a, M.mem a A ∧ GhCodePair w f g a g c))

include Z in
theorem gh_norm_two_lanes_exists {w R f g H A : M.Domain} :
    ∃ O, GhNormTwoLanes w R f g H A O := by
  obtainₛ O,law := ⟪c ∈ R | (∃ h ∈ H, GhCodePair(w,f,g,h,f,c)) ∨ (∃ a ∈ A, GhCodePair(w,f,g,a,g,c))⟫
  exact ⟨O,law⟩

noncomputable def ghNormLaneAt {m} (a t p q : Fin m) : Rt_form_m m :=
  kc_rt_rename_m gh_real_edge_t (fun i => [a,t,p,q].get i)

theorem gh_norm_lanes_read {w R f g H A O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (tagged : GhNormTwoLanes w R f g H A O) :
    (∀ z, M.mem z R → (M.mem z H ↔ Rt_truth_d O R gh_real_edge_t (fun i => [z,f,f,g].get i))) ∧
    (∀ z, M.mem z R → (M.mem z A ↔ Rt_truth_d O R gh_real_edge_t (fun i => [z,g,f,g].get i))) := by
  have qR : M.MemberSubset O R := fun c co => ((tagged c).mp co).1
  have rf z (zr : M.mem z R) := fn0_of_function_l K ((real.2 z).mp zr)
  have ne := gh_index_distinct Z real.1 idx
  constructor
  · intro z zr
    refine ((gh_real_edge_truth Z real idx.fst qR).trans ?_).symm
    constructor
    · rintro ⟨c,zc,co⟩
      rcases ((tagged c).mp co).2 with ⟨h,hh,hc⟩|⟨a,ha,ac⟩
      · exact ((gh_codePair_inj Z idx (rf z zr) idx.fst (rf h (hR h hh)) idx.fst zc hc).1).symm ▸ hh
      · exact (ne (gh_codePair_inj Z idx (rf z zr) idx.fst (rf a (aR a ha)) idx.snd zc ac).2).elim
    · intro zh
      obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx (rf z zr) idx.fst
      exact ⟨c,pc,(tagged c).mpr ⟨(real.2 c).mpr (fn0_function_l K pc.1),.inl ⟨z,zh,pc⟩⟩⟩
  · intro z zr
    refine ((gh_real_edge_truth Z real idx.fst qR).trans ?_).symm
    constructor
    · rintro ⟨c,zc,co⟩
      rcases ((tagged c).mp co).2 with ⟨h,hh,hc⟩|⟨a,ha,ac⟩
      · exact (ne (gh_codePair_inj Z idx (rf h (hR h hh)) idx.fst (rf z zr) idx.snd hc zc).2).elim
      · exact ((gh_codePair_inj Z idx (rf z zr) idx.snd (rf a (aR a ha)) idx.snd zc ac).1).symm ▸ ha
    · intro za
      obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx (rf z zr) idx.snd
      exact ⟨c,pc,(tagged c).mpr ⟨(real.2 c).mpr (fn0_function_l K pc.1),.inr ⟨z,za,pc⟩⟩⟩

theorem gh_norm_lanes_read_at {w R f g H A O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (tagged : GhNormTwoLanes w R f g H A O)
    {m} (a p q : Fin m) (v : Fin m → M.Domain) (vf : v p = f) (vg : v q = g) (ar : M.mem (v a) R) :
    (M.mem (v a) H ↔ Rt_truth_d O R (ghNormLaneAt a p p q) v) ∧
    (M.mem (v a) A ↔ Rt_truth_d O R (ghNormLaneAt a q p q) v) := by
  have eq₀ : v ∘ (fun i : Fin 4 => [a,p,p,q].get i) = (fun i => [v a,f,f,g].get i) :=
    funext (Fin.cases rfl (Fin.cases vf (Fin.cases vf (Fin.cases vg (fun i => i.elim0)))))
  have eq₁ : v ∘ (fun i : Fin 4 => [a,q,p,q].get i) = (fun i => [v a,g,f,g].get i) :=
    funext (Fin.cases rfl (Fin.cases vg (Fin.cases vf (Fin.cases vg (fun i => i.elim0)))))
  have ⟨r₀,r₁⟩ := gh_norm_lanes_read Z real idx hR aR tagged
  exact ⟨(r₀ _ ar).trans ((kc_rt_rename_truth_l gh_real_edge_t _ O R v).trans (iff_of_eq
    (congrArg (Rt_truth_d O R gh_real_edge_t) eq₀))).symm,
    (r₁ _ ar).trans ((kc_rt_rename_truth_l gh_real_edge_t _ O R v).trans (iff_of_eq
      (congrArg (Rt_truth_d O R gh_real_edge_t) eq₁))).symm⟩

noncomputable def ghNormPackedLanes (w R f g A H : M.Domain) : M.Domain :=
  Classical.choose (gh_norm_two_lanes_exists Z (w:=w) (R:=R) (f:=f) (g:=g) (H:=H) (A:=A))
theorem gh_norm_packed_lanes_law (w R f g A H : M.Domain) :
    GhNormTwoLanes w R f g H A (ghNormPackedLanes Z w R f g A H) :=
  Classical.choose_spec (gh_norm_two_lanes_exists Z)

theorem gh_norm_packed_lanes_inj {w R f g A H Y : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (aR : M.MemberSubset A R) (hR : M.MemberSubset H R) (yR : M.MemberSubset Y R)
    (eq : ghNormPackedLanes Z w R f g A H = ghNormPackedLanes Z w R f g A Y) : H=Y := by
  have h := (gh_norm_lanes_read Z real idx hR aR (gh_norm_packed_lanes_law Z w R f g A H)).1
  have y := (gh_norm_lanes_read Z real idx yR aR (gh_norm_packed_lanes_law Z w R f g A Y)).1
  rw [eq] at h
  exact Z.1.eq_of_same_members H Y fun z => ⟨fun q => (y z (hR z q)).mpr ((h z (hR z q)).mp q),
    fun q => (h z (yR z q)).mpr ((y z (yR z q)).mp q)⟩

/-- Run any helper test against its g lane in the two-part oracle. -/
noncomputable def ghNormReadHelper {n m} (φ : Rt_form_m n)
    (a : Fin n → Fin m) (p q : Fin m) : Rt_form_m m :=
  gh_rt_decode_m gh_real_edge_t φ a (fun i => [q,p,q].get i)

theorem gh_norm_read_helper_exact {w R f g H A O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (tagged : GhNormTwoLanes w R f g H A O)
    {n m} (φ : Rt_form_m n) (a : Fin n → Fin m) (p q : Fin m) (v : Fin m → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v (a i)) R) :
    Rt_truth_d O R (ghNormReadHelper φ a p q) v ↔ Rt_truth_d A R φ (v ∘ a) := by
  let b : Fin 3 → Fin m := fun i => [q,p,q].get i
  have eq : (v ∘ b) = (fun i : Fin 3 => [g,f,g].get i) :=
    funext (Fin.cases vg (Fin.cases vf (Fin.cases vg (fun i => i.elim0))))
  have form z : (Fin.cases z (v ∘ b) : Fin 4 → M.Domain) = (fun i => [z,g,f,g].get i) := by
    rw [eq]
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  exact gh_rt_decode_truth gh_real_edge_t φ a b v (fun z zr => by
    rw [form z]
    exact (gh_norm_lanes_read Z real idx hR aR tagged).2 z zr) vr

#print axioms gh_norm_lanes_read
#print axioms gh_norm_packed_lanes_inj
#print axioms gh_norm_read_helper_exact
end UltimateL.Intro.RankMarker