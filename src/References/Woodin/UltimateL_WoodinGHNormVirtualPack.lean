import UltimateL_WoodinGHNormConcreteParser

/-! A generator or a row can be read pointwise from a certificate,
without first naming it as a separate oracle. The arithmetic lane is
unchanged by replacing the main lane by that virtual predicate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def virtualOr {k} (p q : Rt_form_m k) : Rt_form_m k :=
  .neg (.conj (.neg p) (.neg q))

private theorem virtual_or_eval {k} {R O : M.Domain} (p q : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d O R (virtualOr p q) v ↔ Rt_truth_d O R p v ∨ Rt_truth_d O R q v :=
  ⟨fun h => (Classical.em (Rt_truth_d O R p v)).elim Or.inl
    (fun np => .inr (Classical.byContradiction fun nq => h ⟨np,nq⟩)),
    fun h ⟨np,nq⟩ => h.elim np nq⟩

/-- Input is a packed query. The new f lane is the literal row
reader; the g lane still reads the original arithmetic oracle. -/
noncomputable def ghNormVirtualPack_t {k} (row : Rt_form_m (k+1))
    (p q : Fin k) : Rt_form_m (k+1) :=
  .existsR (virtualOr
    (.conj (ghNormPairAt 0 p.succ.succ p.succ.succ q.succ.succ 1)
      (kc_rt_rename_m row (Fin.cases 0 (fun i => i.succ.succ))))
    (.conj (ghNormPairAt 0 q.succ.succ p.succ.succ q.succ.succ 1)
      (ghNormLaneAt 0 q.succ.succ p.succ.succ q.succ.succ)))

/-- Literal substitution into the main component of the oracle.
There is no new free real-set parameter in the compiled matrix. -/
theorem gh_norm_virtual_pack_exact {w R f g A H Y : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (aR : M.MemberSubset A R) (hR : M.MemberSubset H R) (yR : M.MemberSubset Y R)
    {k} (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (row : Rt_form_m (k+1))
    (read : ∀ z, M.mem z R → (M.mem z Y ↔
      Rt_truth_d (ghNormPackedLanes Z w R f g A H) R row (Fin.cases z v))) :
    ∀ c, M.mem c R → (M.mem c (ghNormPackedLanes Z w R f g A Y) ↔
      Rt_truth_d (ghNormPackedLanes Z w R f g A H) R (ghNormVirtualPack_t row p q) (Fin.cases c v)) := by
  intro c cr
  let O := ghNormPackedLanes Z w R f g A H
  let tag := gh_norm_packed_lanes_law Z w R f g A H
  have body (z : M.Domain) (zr : M.mem z R) :
      let s : Fin (k+2) → M.Domain := Fin.cases z (Fin.cases c v)
      Rt_truth_d O R (virtualOr
        (.conj (ghNormPairAt 0 p.succ.succ p.succ.succ q.succ.succ 1)
          (kc_rt_rename_m row (Fin.cases 0 (fun i => i.succ.succ))))
        (.conj (ghNormPairAt 0 q.succ.succ p.succ.succ q.succ.succ 1)
          (ghNormLaneAt 0 q.succ.succ p.succ.succ q.succ.succ))) s ↔
        (GhCodePair w f g z f c ∧ M.mem z Y) ∨ (GhCodePair w f g z g c ∧ M.mem z A) := by
    let s : Fin (k+2) → M.Domain := Fin.cases z (Fin.cases c v)
    have sr : ∀ i, M.mem (s i) R := Fin.cases zr (Fin.cases cr vr)
    have sf : s p.succ.succ = f := vf
    have sg : s q.succ.succ = g := vg
    have si : Kc_index_d J w (s p.succ.succ) (s q.succ.succ) := sf.symm ▸ sg.symm ▸ idx
    have pairF := gh_norm_pair_at_truth (O:=O) Z real s 0 p.succ.succ p.succ.succ q.succ.succ 1 si sr
    have pairG := gh_norm_pair_at_truth (O:=O) Z real s 0 q.succ.succ p.succ.succ q.succ.succ 1 si sr
    have sz : s 0 = z := rfl
    have sc : s 1 = c := rfl
    let a : Fin (k+1) → Fin (k+2) := Fin.cases 0 (fun i : Fin k => i.succ.succ)
    have eq : s ∘ a = Fin.cases z v := funext (Fin.cases rfl (fun _ => rfl))
    have bit := kc_rt_rename_truth_l row a O R s
    rw [eq] at bit
    exact (virtual_or_eval _ _ s).trans (or_congr
      (and_congr (by simpa only [sz,sc,sf,sg] using pairF) (bit.trans (read z zr).symm))
      (and_congr (by simpa only [sz,sc,sf,sg] using pairG)
        (gh_norm_lanes_read_at Z real idx hR aR tag 0 p.succ.succ q.succ.succ s sf sg zr).2.symm))
  have law := gh_norm_packed_lanes_law Z w R f g A Y c
  constructor
  · intro cy
    rcases (law.mp cy).2 with ⟨z,zy,zc⟩ | ⟨z,za,zc⟩
    · have zr := yR z zy
      exact ⟨z,zr,(body z zr).mpr (.inl ⟨zc,zy⟩)⟩
    · have zr := aR z za
      exact ⟨z,zr,(body z zr).mpr (.inr ⟨zc,za⟩)⟩
  · rintro ⟨z,zr,test⟩
    rcases (body z zr).mp test with ⟨zc,zy⟩ | ⟨zc,za⟩
    · exact law.mpr ⟨cr,.inl ⟨z,zy,zc⟩⟩
    · exact law.mpr ⟨cr,.inr ⟨z,za,zc⟩⟩

#print axioms gh_norm_virtual_pack_exact
end UltimateL.Intro.RankMarker