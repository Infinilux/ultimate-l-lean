import UltimateL_WoodinGHNormVirtualPack
import UltimateL_WoodinGHNormIntrinsicConeTest
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


noncomputable def ghNormVirtualGood {k} (row : Rt_form_m (k+1)) (p q : Fin k)
    (ok : Rt_form_m (k+1)) : Rt_form_m (k+1) :=
  gh_rt_decode_m (ghNormVirtualPack_t row p q) ok id Fin.succ

private noncomputable def normLiteralAsk {k} (p q : Fin k)
    (ask : Rt_form_m (k+2)) : Rt_form_m (k+2) :=
  gh_rt_decode_m ask gh_real_edge_t (fun i=>[0,p.succ.succ,p.succ.succ,q.succ.succ].get i) Fin.succ

/-- Ask the virtual signed pullback on a literal real z, not on the raw
packed query z. The inner decoder selects the main lane of the pullback. -/
noncomputable def ghNormVirtualLiteralAsk {k} (row : Rt_form_m (k+1)) (p q : Fin k)
    (ask : Rt_form_m (k+2)) : Rt_form_m (k+2) :=
  gh_rt_decode_m (ghNormVirtualPack_t row p q) (normLiteralAsk p q ask) id (fun i=>i.succ.succ)

theorem gh_norm_virtual_signed_replies {k} {b : Basis M} {R f g H A B : M.Domain}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (bR : M.MemberSubset B R)
    (p q : Fin k) (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask)
    (row : Rt_form_m (k+1))
    (bit : ∀ z, M.mem z R → (M.mem z B ↔
      Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R row (Fin.cases z v))) :
    let O := ghNormPackedLanes Z b.w R f g A H
    (∀ c,M.mem c R → (Rt_truth_d O R (ghNormVirtualGood row p q ok) (Fin.cases c v) ↔
      ∃ Y,GhNormSignedCodeCell (b:=b) R f g B c Y)) ∧
    ∀ c Y,GhNormSignedCodeCell (b:=b) R f g B c Y → ∀ z,M.mem z R →
      (Rt_truth_d O R (ghNormVirtualLiteralAsk row p q ask) (Fin.cases z (Fin.cases c v)) ↔ M.mem z Y) := by
  dsimp only
  let pack := ghNormPackedLanes Z b.w R f g A
  let virtual := ghNormVirtualPack_t row p q
  have read := gh_norm_virtual_pack_exact Z basis.reals idx aR hR bR p q v vf vg vr row bit
  constructor
  · intro c cr
    let s : Fin (k+1)→M.Domain := Fin.cases c v
    have eq : s ∘ Fin.succ=v := rfl
    exact (gh_rt_decode_truth virtual ok id Fin.succ s (fun z zr=>by simpa only [eq] using read z zr)
      (Fin.cases cr vr)).trans (parser.valid B c bR cr)
  · intro c Y cell z zr
    let s : Fin (k+2)→M.Domain := Fin.cases z (Fin.cases c v)
    let τ : Fin 4→Fin (k+2) := fun i=>[0,p.succ.succ,p.succ.succ,q.succ.succ].get i
    have vs : ∀ i,M.mem (s i) R := Fin.cases zr (Fin.cases cell.1 vr)
    have eq : s ∘ (fun i : Fin k=>i.succ.succ)=v := rfl
    have eq' : s ∘ Fin.succ = Fin.cases c v := rfl
    have arg : s ∘ τ = fun i=>[z,f,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases vf (Fin.cases vf (Fin.cases vg (fun i=>i.elim0)))))
    have outer := gh_rt_decode_truth virtual (normLiteralAsk p q ask) id (fun i=>i.succ.succ) s
      (fun u ur=>by simpa only [eq] using read u ur) vs
    have inner := gh_rt_decode_truth ask gh_real_edge_t τ Fin.succ s
      (fun u ur=>by simpa only [eq'] using parser.read B c Y bR cell u ur) (fun i=>vs _)
    exact outer.trans (inner.trans ((Iff.of_eq (congrArg (Rt_truth_d (pack Y) R gh_real_edge_t) arg)).trans
      ((gh_norm_lanes_read Z basis.reals idx (gh_norm_signed_cell_subset cell) aR
        (gh_norm_packed_lanes_law Z b.w R f g A Y)).1 z zr).symm))

#print axioms gh_norm_virtual_signed_replies
end UltimateL.Intro.RankMarker