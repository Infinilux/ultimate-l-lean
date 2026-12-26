import UBRelativeHCCode
import UBRelativeDeltaBound
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

/-- The response real includes its own local HC witness. No fixed
enumeration of the full degree-alphabet is required. -/
theorem vp_hc_quotient_surjected {w o f g R S D U F V X Q : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (ix:Kc_index_d J w f g)
    (space:RelDegreeSpace R S D) (law:RelMartin R S D U)
    (secs:RelSectionSet D F V X) (quo:RelQuotient U X Q)
    (nonempty:∃ q,M.mem q Q)
    (loc:∀ s,M.mem s X→∀ y,M.mem y R→∀ d,RelDegree R S y d→
      ∃ a b,Entry_d M d a s∧M.mem b R∧RelLe S b y∧HCDecoded (M:=M) w o f g b a) :
    ∃ H,M.IsSetFunctionFromTo J H R Q∧M.IsSetSurjectiveOnto J H R Q := by
  have ultra := relative_martin_maximal Z real ad space law
  obtain ⟨q₀,q₀Q⟩ := nonempty
  obtain ⟨T,words⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨idx,num⟩ := gs_number_exists_l J Z real.1 words
  obtain ⟨L,H,clock,uniform⟩ := relative_clock Z (S:=S) real.1
  obtainₛ C,un := ⟪R ∪ Q⟫
  obtainₛ W,_rel,rw := ⟪p,q∈C | p∈R∧q∈Q∧∃ s∈X,RelClass(U,X,s,q)∧
    VpHCStrategyCode(w,o,f,g,R,S,L,H,idx,p,s)⟫ using J
  have uniq p q r (pq:Entry_d M p q W) (pr:Entry_d M p r W) : q=r := by
    obtain ⟨_,_,pR,qq,s,sX,sq,sc⟩ := (rw p q).mp pq
    obtain ⟨_,_,_,rq,t,tX,tr,tc⟩ := (rw p r).mp pr
    exact relative_class_mod_eq Z ultra.1 secs sX tX sq tr
      (vp_hc_strategy_code_unique Z real ad space law words num clock uniform pR ix sc tc)
  have all q (qq:M.mem q Q) : ∃ p,M.mem p R∧Entry_d M p q W := by
    obtain ⟨s,sX,sq⟩ := (quo q).mp qq
    obtain ⟨c,cr,code⟩ := vp_hc_strategy_code_exists Z real ad space (fn0_function_l K ((secs s).mp sX).1).1
      words num clock uniform (loc s sX)
    exact ⟨c,cr,(rw c q).mpr ⟨(un c).mpr (.inl cr),(un q).mpr (.inr qq),cr,qq,s,sX,sq,code⟩⟩
  obtainₛ (point) A,af,read := ⟪p∈R ↦ q∈Q | entry_sat_l(p,q,W)∨
    ((∀ r∈Q,¬entry_sat_l(p,r,W))∧q=q₀)⟫ using J
  case value =>
    intro p pr
    by_cases yes:∃ q,M.mem q Q∧Entry_d M p q W
    · obtain ⟨q,qq,pq⟩ := yes
      exact ⟨q,qq,.inl pq,fun r h=>h.elim (fun pr=> (uniq p r q pr pq).symm)
        (fun no=>(no.1 q qq pq).elim)⟩
    · exact ⟨q₀,q₀Q,.inr ⟨fun r rq pr=>yes ⟨r,rq,pr⟩,rfl⟩,
        fun r h=>h.elim (fun pr=>(yes ⟨r,((rw p r).mp pr).2.2.2.1,pr⟩).elim) (fun h=>h.2.symm)⟩
  exact ⟨A,af,fun q qq=>(all q qq).elim fun p hp=>⟨p,hp.1,(read p q).mpr ⟨hp.1,.inl hp.2⟩⟩⟩

#print axioms vp_hc_quotient_surjected
end UltimateL.HODSeat.RelativeDegree
