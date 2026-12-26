import UBStrongCodeMeasureSource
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

/-- Actual nonmaximal-code endpoint, before alphabet conjugation:
one set-sized wellorderable quotient code has a good countable
strategy-closed range witnessing every desired payoff real, for
every proposed strategy. No extra capture or completeness
hypothesis on the global quotient is used. -/
theorem vp_nonmaximal_quotient_system {w R θ o S P A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x)
    (sub : M.MemberSubset A R) (non : ∃ y,M.mem y A)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ Q δ f C B L z E T,M.IsOrdinal δ ∧ M.mem δ θ ∧ M.IsSetBijectionFromTo J f Q δ ∧ M.mem z Q ∧
      (∀ q k,Rd_entry_d q k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m) ∧
      ∀ H σ,Fseq_space_d J w Q H → M.IsSetFunctionFromTo J σ H Q →
        ∀ y,M.mem y A → ∃ P' e,M.MemberSubset P' Q ∧ M.IsSetFunctionFromTo J e w P' ∧
          M.IsSetSurjectiveOnto J e w P' ∧
          (∀ h,M.mem h H → ∀ q,Rd_entry_d h q σ →
            (∀ t,VpRange h t → M.mem t P') → M.mem q P') ∧
          VpGameGood R A C B L z E T P' ∧ VpGameOutput C B L z E T P' y := by
  obtain ⟨D,U,B₀,F,V,X,Q,L₀,δ,Good,space,law,cut,range,secs,quo,well,otp,δθ,gu,counted⟩ :=
    vp_actual_cutoff_source Z real ad dc theta empty sord pord no
  have ultra := relative_martin_maximal Z real ad space law
  have cc := relative_martin_complete Z real dc space law
  obtain ⟨f,fb⟩ := otp.equinumerous Z J well
  have oδ := otp.isOrdinal Z J well
  obtain ⟨y0,y0A⟩ := non
  obtain ⟨C₀,c₀u,c₀law⟩ := vp_degree_contains_real_large Z space law (sub y0 y0A)
  obtain ⟨Good',good'u,good'G,good'C⟩ := ultra.1.2.2.2 Good C₀ gu c₀u
  obtain ⟨I,C₁,cf,C₂,cg⟩ := vp_relative_code_graph Z space real sub sord φ closed pay
  have oz := Structure.IsOrdinal.of_no_members empty
  have zero d a (da : Rd_entry_d d a F) : M.mem o a := by
    obtain ⟨oa,t,ta⟩ := vp_relative_cut_ordinal Z cut da
    rcases KP.ordinal_trichotomy_l K oz (oa.mem ta) with eq|lt|gt
    · exact eq.symm ▸ ta
    · exact oa.transitive t ta o lt
    · exact (empty t gt).elim
  obtain ⟨d,dd⟩ := ultra.2.1 D ultra.1.2.1
  obtain ⟨a,aB,da⟩ := cut.1.2.2 d dd
  have zV := (range o).mpr ⟨a,aB,zero d a da⟩
  have payload d h (dg : M.mem d Good') (dh : Rd_entry_d d h F) :
      ∃ a b l z E T,VpPortableCode w R A cf d h a b l z E T :=
    vp_local_portable_code Z real sub sord φ closed pay space cut cg dh
      ⟨y0,y0A,((c₀law d).mp (good'C d dg)).2⟩
  obtain ⟨C,B,L,z,E,T,zQ,digitBound,sys⟩ := vp_actual_quotient_system Z real.1 dc ultra cc secs cut.1 range
    (fun d a da=>(vp_relative_cut_ordinal Z cut da).1) zero oz zV quo cg.2.1 good'u
    (fun d a dg da=>counted d a (good'G d dg) da) payload
  refine ⟨Q,δ,f,C,B,L,z,E,T,oδ,δθ,fb,zQ,digitBound,fun H σ Hf σf y ya=>?_⟩
  obtain ⟨A₀,a₀u,a₀law⟩ := vp_degree_contains_real_large Z space law (sub y ya)
  obtain ⟨d,P',e,da₀,Psub,ef,eo,cl,good,complete⟩ := sys H σ Hf σf A₀ a₀u
  exact ⟨P',e,Psub,ef,eo,cl,good,complete y ya ((a₀law d).mp da₀).2⟩

#print axioms vp_nonmaximal_quotient_system
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
