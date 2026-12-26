import UBStrongCodeStrategyRelabel
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2800000

/-- End-to-end actual nonmaximal-code construction on an actual
ordinal alphabet strictly below Θ. Each proposed strategy admits
a good closed countable range witnessing any prescribed true real
in A. This is stronger than the coverage needed for Larson 11.1.6
and uses no global representative filter selection. -/
theorem vp_nonmaximal_ordinal_system {w R θ o S P A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x)
    (sub : M.MemberSubset A R) (non : ∃ y,M.mem y A)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ δ C B L z E T,M.IsOrdinal δ ∧ M.mem δ θ ∧ M.mem z δ ∧
      (∀ q k,Rd_entry_d q k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m) ∧
      ∀ H σ,Fseq_space_d J w δ H → M.IsSetFunctionFromTo J σ H δ →
        ∀ y,M.mem y A → ∃ P' e,M.MemberSubset P' δ ∧ M.IsSetFunctionFromTo J e w P' ∧
          M.IsSetSurjectiveOnto J e w P' ∧
          (∀ h,M.mem h H → ∀ q,Rd_entry_d h q σ →
            (∀ t,VpRange h t → M.mem t P') → M.mem q P') ∧
          VpGameGood R A C B L z E T P' ∧ VpGameOutput C B L z E T P' y := by
  obtain ⟨Q,δ,f,C,B,L,z,E,T,oδ,δθ,fb,zQ,digitBound,sys⟩ :=
    vp_nonmaximal_quotient_system Z real ad dc theta empty sord pord no sub non φ closed pay
  obtain ⟨C',B',L',z',E',T',rel,pull⟩ := vp_relabel_code Z (C:=C) (B:=B) (L:=L) (E:=E) (T:=T) fb zQ
  have z'δ := fb.1.1.output_mem_of_pairMember rel.zero
  obtain ⟨H,Hf⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  have digitBound' r k (rk : Rd_entry_d r k T') : ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m := by
    obtain ⟨q,_,qk⟩ := pull r k rk
    exact digitBound q k qk
  refine ⟨δ,C',B',L',z',E',T',oδ,δθ,z'δ,digitBound',fun H' σ' H'f σ'f y ya=>?_⟩
  obtain ⟨g,σ,gb,gr,σf,align⟩ := vp_strategy_conjugate Z real.1 fb Hf H'f σ'f
  obtain ⟨P₀,e,ps,ef,eo,cl,good,out⟩ := sys H σ Hf σf y ya
  obtain ⟨P',e',ps',e'f,e'o,range,cl'⟩ :=
    vp_relabel_closed_range Z real.1 fb gb Hf gr σf align ps ef eo cl
  have decode y := vp_relabel_output_equiv Z (y:=y) fb rel ps ps' range
  exact ⟨P',e',ps',e'f,e'o,cl',fun y yr out=>
    good y yr ((decode y).mpr out),(decode y).mp out⟩

#print axioms vp_nonmaximal_ordinal_system
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
