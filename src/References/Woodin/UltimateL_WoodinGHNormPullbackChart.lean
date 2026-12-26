import UltimateL_WoodinGHNormCompareSets
import UltimateL_WoodinGHNormPackedLanesRead

/-! Two f-tag projections expose the *actual* chart of a signed
pullback. The intermediate tagged certificate does not become a new
oracle parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private def up4 {k} (i : Fin k) : Fin (k+4) := i.succ.succ.succ.succ

/-- The object and signed map occupy the first two slots. The result
is the untagged data-lane membership in the signed pullback. -/
noncomputable def ghNormPullbackChart_t {k} (p q : Fin k)
    (ask : Rt_form_m (k+2)) : Rt_form_m (k+2) :=
  .existsR (.existsR (.conj
    (ghNormPairAt 2 (up4 p) (up4 p) (up4 q) 1)
    (.conj (ghNormPairAt 1 (up4 p) (up4 p) (up4 q) 0)
      (kc_rt_rename_m ask (Fin.cases 0 (Fin.cases 3 up4))))))

theorem gh_norm_pullback_chart_from_main_lane {b : Basis M} {w R f g H A c Y L z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hr : M.MemberSubset H R) (ar' : M.MemberSubset A R)
    (zr : M.mem z R) (lane : GhNormMainLane (M:=M) w R f g Y L)
    (cell : GhNormSignedCodeCell (b:=b) R f g H c Y)
    {k} (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀i, M.mem (v i) R)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z w R f g A) v ok ask) :
    Rt_truth_d (ghNormPackedLanes Z w R f g A H) R (ghNormPullbackChart_t p q ask)
      (Fin.cases z (Fin.cases c v)) ↔ M.mem z L := by
  let pack := ghNormPackedLanes Z w R f g A
  let O := pack H
  have yr := gh_norm_signed_cell_subset cell
  have edge : Rt_truth_d Y R gh_real_edge_t (fun i => [z,f,f,g].get i) ↔
      ∃ c, M.mem c Y ∧ GhCodePair w f g z f c :=
    (gh_real_edge_truth Z real idx.fst yr).trans (exists_congr fun _ => and_comm)
  let tr := (lane.2 z zr).trans edge.symm
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have body (a l : M.Domain) (ar : M.mem a R) (lr' : M.mem l R) :
      let s : Fin (k+4) → M.Domain := Fin.cases l (Fin.cases a (Fin.cases z (Fin.cases c v)))
      Rt_truth_d O R (.conj (ghNormPairAt 2 (up4 p) (up4 p) (up4 q) 1)
       (.conj (ghNormPairAt 1 (up4 p) (up4 p) (up4 q) 0)
        (kc_rt_rename_m ask (Fin.cases 0 (Fin.cases 3 up4))))) s ↔
      GhCodePair w f g z f a ∧ GhCodePair w f g a f l ∧ M.mem l (pack Y) := by
    let s : Fin (k+4) → M.Domain := Fin.cases l (Fin.cases a (Fin.cases z (Fin.cases c v)))
    let sp := up4 p
    let sq := up4 q
    have sr : ∀i, M.mem (s i) R := Fin.cases lr' (Fin.cases ar (Fin.cases zr (Fin.cases cell.1 vr)))
    have sf : s sp=f := vf
    have sg : s sq=g := vg
    have si : Kc_index_d J w (s sp) (s sq) := sf.symm ▸ sg.symm ▸ idx
    have sz : s 2=z := rfl
    have sa : s 1=a := rfl
    have sl : s 0=l := rfl
    have eq : s ∘ Fin.cases 0 (Fin.cases 3 up4) = Fin.cases l (Fin.cases c v) :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    refine and_congr ?_ (and_congr ?_ ?_)
    · simpa only [sf,sg,sz,sa] using gh_norm_pair_at_truth (O:=O) Z real s 2 sp sp sq 1 si sr
    · simpa only [sf,sg,sa,sl] using gh_norm_pair_at_truth (O:=O) Z real s 1 sp sp sq 0 si sr
    · have rd := kc_rt_rename_truth_l ask (Fin.cases 0 (Fin.cases 3 up4)) O R s
      rw [eq] at rd
      exact rd.trans (parser.read H c Y hr cell l lr').symm
  have data (a l : M.Domain) (ar : M.mem a R) (pa : GhCodePair w f g z f a)
      (pl : GhCodePair w f g a f l) : M.mem l (pack Y) ↔ M.mem z L := by
    have ea := (gh_real_edge_truth Z real idx.fst yr).trans
      (show (∃ c', GhCodePair w f g z f c' ∧ M.mem c' Y) ↔ M.mem a Y from
        ⟨fun ⟨c',pc,cy⟩ => (gh_pair_unique Z idx (rf z zr) idx.fst pc pa) ▸ cy,fun ay => ⟨a,pa,ay⟩⟩)
    have el := (gh_real_edge_truth Z real idx.fst (parser.packSubset Y yr)).trans
      (show (∃ c', GhCodePair w f g a f c' ∧ M.mem c' (pack Y)) ↔ M.mem l (pack Y) from
        ⟨fun ⟨c',pc,cy⟩ => (gh_pair_unique Z idx (rf a ar) idx.fst pc pl) ▸ cy,fun ly => ⟨l,pl,ly⟩⟩)
    exact el.symm.trans (((gh_norm_lanes_read Z real idx yr ar' (gh_norm_packed_lanes_law Z w R f g A Y)).1 a ar).symm.trans
                (ea.symm.trans tr.symm))
  constructor
  · rintro ⟨a,ar,l,lr',h⟩
    obtain ⟨pa,pl,py⟩ := (body a l ar lr').mp h
    exact (data a l ar pa pl).mp py
  · intro hz
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (rf z zr) idx.fst
    have ar := (real.2 a).mpr (fn0_function_l K pa.1)
    obtain ⟨l,pl⟩ := gh_codePair_exists Z real.1 idx (rf a ar) idx.fst
    have lr' := (real.2 l).mpr (fn0_function_l K pl.1)
    exact ⟨a,ar,l,lr',(body a l ar lr').mpr ⟨pa,pl,(data a l ar pa pl).mpr hz⟩⟩

/-- The two-lane special case of the literal main-lane readback. -/
theorem gh_norm_pullback_chart_exact {b : Basis M} {w R f g H A c Y L C z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hr : M.MemberSubset H R) (ar' : M.MemberSubset A R) (lr : M.MemberSubset L R) (cr : M.MemberSubset C R)
    (zr : M.mem z R) (tag : GhNormTwoLanes w R f g L C Y)
    (cell : GhNormSignedCodeCell (b:=b) R f g H c Y)
    {k} (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀i, M.mem (v i) R)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z w R f g A) v ok ask) :
    Rt_truth_d (ghNormPackedLanes Z w R f g A H) R (ghNormPullbackChart_t p q ask)
      (Fin.cases z (Fin.cases c v)) ↔ M.mem z L :=
  gh_norm_pullback_chart_from_main_lane Z real idx hr ar' zr
    ⟨lr,fun u ur => ((gh_norm_lanes_read Z real idx lr cr tag).1 u ur).trans
      ((gh_real_edge_truth Z real idx.fst (gh_norm_signed_cell_subset cell)).trans
        (exists_congr fun _ => and_comm))⟩ cell p q v vf vg vr parser

#print axioms gh_norm_pullback_chart_from_main_lane
#print axioms gh_norm_pullback_chart_exact
end UltimateL.Intro.RankMarker
