import UBFixedPresentedRawPin
import ColumnPresentedDiagram
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000
attribute [local irreducible] vpBisim

def VpRawRootEquality (w R f g c F L s p D' E' t:M.Domain) : Prop :=
  ∃d,M.mem d R∧∃e,M.mem e R∧VpRawGraphPin w R f g c F L p d false∧VpRawGraphPin w R f g c F L p e true∧
    vpBisim.realTruth R F L (fun i=>[s,t].get i) (fun i=>[d,e,D',E'].get i)

/-- Membership of an actual rooted HC object in an uncountable
ordinal-indexed graph is tested through its literal raw HC code
and the genuine bounded bisimulation. All five argument names
vary. The zero-root ordinal representative is retained explicitly. -/
theorem vp_raw_root_pointclass {w R θ f g c F L:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (eq:GhBinaryTest Z w R θ (VpRankEq (M:=M) F)) (bits:VpTernaryTest Z w R θ (VpRelBit (M:=M) F L))
    (diag:GhBinaryTest Z w R θ (fun p d=>VpRawGraphPin (M:=M) w R f g c F L p d false))
    (edge:GhBinaryTest Z w R θ (fun p e=>VpRawGraphPin (M:=M) w R f g c F L p e true))
    {s p d e t:M.Domain→M.Domain} (sn:GhRealName (M:=M) w s) (pn:GhRealName (M:=M) w p)
    (dn:GhRealName (M:=M) w d) (en:GhRealName (M:=M) w e) (tn:GhRealName (M:=M) w t):
    GhPointclass Z w R θ (fun x=>VpRawRootEquality w R f g c F L (s x) (p x) (d x) (e x) (t x)) := by
  obtain ⟨l,r,co⟩:=gh_coordinates Z real
  apply gh_pc_ex Z real ad dc th co (body:=fun x a=>∃b,M.mem b R∧VpRawGraphPin w R f g c F L (p x) a false∧
    VpRawGraphPin w R f g c F L (p x) b true∧vpBisim.realTruth R F L (fun i=>[s x,t x].get i) (fun i=>[a,b,d x,e x].get i))
  apply gh_pc_ex Z real ad dc th co (body:=fun x b=>VpRawGraphPin w R f g c F L (p (l x)) (r x) false∧
    VpRawGraphPin w R f g c F L (p (l x)) b true∧vpBisim.realTruth R F L (fun i=>[s (l x),t (l x)].get i) (fun i=>[r x,b,d (l x),e (l x)].get i))
  have s₁ : GhRealName (M:=M) w (fun x=>s (l x)):=gh_real_comp Z real sn co.1
  have p₁ : GhRealName (M:=M) w (fun x=>p (l x)):=gh_real_comp Z real pn co.1
  have d₁ : GhRealName (M:=M) w (fun x=>d (l x)):=gh_real_comp Z real dn co.1
  have e₁ : GhRealName (M:=M) w (fun x=>e (l x)):=gh_real_comp Z real en co.1
  have t₁ : GhRealName (M:=M) w (fun x=>t (l x)):=gh_real_comp Z real tn co.1
  have s₂ : GhRealName (M:=M) w (fun x=>s (l (l x))):=gh_real_comp Z real (f:=fun x=>s (l x)) (g:=l) s₁ co.1
  have p₂ : GhRealName (M:=M) w (fun x=>p (l (l x))):=gh_real_comp Z real (f:=fun x=>p (l x)) (g:=l) p₁ co.1
  have d₂ : GhRealName (M:=M) w (fun x=>d (l (l x))):=gh_real_comp Z real (f:=fun x=>d (l x)) (g:=l) d₁ co.1
  have e₂ : GhRealName (M:=M) w (fun x=>e (l (l x))):=gh_real_comp Z real (f:=fun x=>e (l x)) (g:=l) e₁ co.1
  have t₂ : GhRealName (M:=M) w (fun x=>t (l (l x))):=gh_real_comp Z real (f:=fun x=>t (l x)) (g:=l) t₁ co.1
  have r₁ : GhRealName (M:=M) w (fun x=>r (l x)):=gh_real_comp Z real co.2.1 co.1
  have bis:=vp_small_real_pointclass Z real ad dc th eq bits vpBisim
    (fun x i=>[s (l (l x)),t (l (l x))].get i) (fun x i=>[r (l x),r x,d (l (l x)),e (l (l x))].get i)
    (Fin.cases s₂ (Fin.cases t₂ (fun i=>i.elim0)))
    (Fin.cases r₁ (Fin.cases co.2.1 (Fin.cases d₂ (Fin.cases e₂ (fun i=>i.elim0)))))
  exact gh_pc_and Z real ad dc th (diag p₂ r₁) (gh_pc_and Z real ad dc th (edge p₂ co.2.1) bis)

#print axioms vp_raw_root_pointclass
end UltimateL.RouteCol
