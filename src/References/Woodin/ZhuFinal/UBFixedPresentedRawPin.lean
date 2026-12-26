import UBFixedRawRowsPointclass
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000

def VpRawGraphPin (w R f g c F L p name:M.Domain) (edge:Bool) : Prop :=
  ∀a,M.mem a R→∀b,M.mem b R→(VpRelBit F L name a b↔VpRawRelBit w R f g c F p a b edge)

theorem vp_raw_graph_pin_pointclass {w R θ f g c F L:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (bits:VpTernaryTest Z w R θ (VpRelBit (M:=M) F L)) (edge:Bool)
    (raw:VpTernaryTest Z w R θ (fun p a b=>VpRawRelBit (M:=M) w R f g c F p a b edge)) :
    GhBinaryTest Z w R θ (fun p d=>VpRawGraphPin w R f g c F L p d edge) := by
  intro p d pn dn
  obtain ⟨l,r,co⟩:=gh_coordinates Z real
  apply gh_pc_all Z real ad dc th co (body:=fun x a=>∀b,M.mem b R→
    (VpRelBit F L (d x) a b↔VpRawRelBit w R f g c F (p x) a b edge))
  apply gh_pc_all Z real ad dc th co (body:=fun x b=>
    (VpRelBit F L (d (l x)) (r x) b↔VpRawRelBit w R f g c F (p (l x)) (r x) b edge))
  have pp : GhRealName (M:=M) w (fun x=>p (l x)) := gh_real_comp Z real pn co.1
  have dd : GhRealName (M:=M) w (fun x=>d (l x)) := gh_real_comp Z real dn co.1
  have p₂ : GhRealName (M:=M) w (fun x=>p (l (l x))) := gh_real_comp Z real (f:=fun x=>p (l x)) (g:=l) pp co.1
  have d₂ : GhRealName (M:=M) w (fun x=>d (l (l x))) := gh_real_comp Z real (f:=fun x=>d (l x)) (g:=l) dd co.1
  have r₁ : GhRealName (M:=M) w (fun x=>r (l x)) := gh_real_comp Z real co.2.1 co.1
  exact gh_pc_iff Z real ad dc th (bits d₂ r₁ co.2.1) (raw p₂ r₁ co.2.1)

/-- The pinned relation name is exactly the actual raw ordinal graph,
not merely a relation agreeing on some chosen names. All labels
are covered by the genuine real surjection. -/
theorem vp_raw_graph_pin_read {w R η f g c F L P X p name E:M.Domain}
    (fn:M.IsSetFunctionFromTo I F R η) (fo:M.IsSetSurjectiveOnto I F R η)
    (lf:M.IsSetFunctionFromTo I L R X) (ln:Rd_entry_d name E L)
    (_prod:M.IsCartesianProduct I P η η) (_pow:M.IsPowerSetOf X P)
    (deck:∀n,M.mem n w→(∃p,M.mem p R∧GhPackedRow w f g c n p)∧∀p,GhPackedRow w f g c n p→Rd_entry_d p n F)
    (edge:Bool) :
    VpRawGraphPin w R f g c F L p name edge↔
    ∀i,M.mem i η→∀j,M.mem j η→(Rd_entry_d i j E↔if edge then M.mem i w∧M.mem j w∧Kc_edge_d f g p i j else i=j∧M.mem i w∧Kc_bit_d f g p i i) := by
  have bits a b i j (ai:Rd_entry_d a i F) (bj:Rd_entry_d b j F):
      VpRelBit F L name a b↔Rd_entry_d i j E:=by
    constructor
    · rintro ⟨E',i',j',en,ai',bj',ij⟩
      obtain rfl:=lf.1.2 _ _ _ en ln
      obtain rfl:=fn.1.2 _ _ _ ai' ai
      obtain rfl:=fn.1.2 _ _ _ bj' bj
      exact ij
    · intro ij
      exact ⟨E,i,j,ln,ai,bj,ij⟩
  constructor
  · intro hit i iη j jη
    obtain ⟨a,ar,ai⟩:=fo i iη
    obtain ⟨b,br,bj⟩:=fo j jη
    exact ((bits a b i j ai bj).symm.trans (hit a ar b br)).trans (vp_raw_rel_bit_read Z fn deck ai bj edge)
  · intro hit a ar b br
    obtain ⟨i,iη,ai⟩:=fn.2.2 a ar
    obtain ⟨j,jη,bj⟩:=fn.2.2 b br
    exact ((bits a b i j ai bj).trans (hit i iη j jη)).trans (vp_raw_rel_bit_read Z fn deck ai bj edge).symm

#print axioms vp_raw_graph_pin_pointclass
#print axioms vp_raw_graph_pin_read
end UltimateL.RouteCol
