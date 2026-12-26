import UBRelativeHCReadImage
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

theorem vp_hc_read_section_exists {w o f g R S L H c σ D F B V X z:M.Domain}
    (ff:M.IsSetFunctionFromTo J F D B) (secs:RelSectionSet D F V X)
    (zero:∀ d a,Entry_d M d a F→M.mem z a) (zV:M.mem z V) :
    ∃ t,M.mem t X ∧
      ∀ d a,Entry_d M d a t ↔ M.mem d D ∧
      ((M.mem a V ∧ (∃ b,Entry_d M d b F∧M.mem a b) ∧ VpHCReadValue Z w o f g R S L H c σ d a ∧
        (∀ b,VpHCReadValue Z w o f g R S L H c σ d b→b=a)) ∨
       ((¬∃ b,M.mem b V∧(∃ h,Entry_d M d h F∧M.mem b h)∧
          VpHCReadValue Z w o f g R S L H c σ d b∧
          (∀ h,VpHCReadValue Z w o f g R S L H c σ d h→h=b))∧a=z)) := by
  obtainₛ (point) t,tf,read := ⟪d∈D ↦ a∈V |
    (a∈V ∧ (∃ b,entry_sat_l(d,b,F)∧a∈b) ∧ VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,a) ∧
       (∀ b,VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,b)→b=a))∨
     ((¬∃ b,b∈V∧(∃ h,entry_sat_l(d,h,F)∧b∈h)∧VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,b)∧
         (∀ h,VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,h)→h=b))∧a=z)⟫ using J
  case value =>
    intro d dD
    by_cases h:∃ a,M.mem a V ∧ (∃ b,Entry_d M d b F∧M.mem a b) ∧
      VpHCReadValue Z w o f g R S L H c σ d a ∧
      (∀ b,VpHCReadValue Z w o f g R S L H c σ d b→b=a)
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,ha.1,.inl ha,fun b hb=>hb.elim (fun v=>(ha.2.2.2 b v.2.2.1).symm) (fun v=>(v.1 ⟨a,ha⟩).elim)⟩
    · exact ⟨z,zV,.inr ⟨h,rfl⟩,fun a ha=>ha.elim (fun a=> (h ⟨_,a⟩).elim) (fun a=>a.2.symm)⟩
  have tX : M.mem t X := (secs t).mpr ⟨fn0_of_function_l K tf,fun d b a db da=>by
    rcases ((read d a).mp da).2 with h|h
    · obtain ⟨b',db',ab'⟩ := h.2.1
      exact ff.1.2 d b' b db' db ▸ ab'
    · exact h.2.symm ▸ zero d b db⟩
  exact ⟨t,tX,read⟩
#print axioms vp_hc_read_section_exists
end UltimateL.HODSeat.RelativeDegree
