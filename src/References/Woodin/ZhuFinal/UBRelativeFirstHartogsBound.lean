import UBRelativeFirstHartogsCode
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 6000000

/-- Unlike the second-cardinal quotient, every local ordinal value may
be encoded individually by a real of that same degree. Consequently no
strictly stronger relative constructibility degree is required here. -/
theorem vp_first_graph_delta_bound {w R θ S D U B F:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (theta:Theta J R θ)
    (space:RelDegreeSpace R S D) (law:RelMartin R S D U)
    (graph:VpFirstGraph Z S D B F) :
    ∃ V X Q L δ,
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ := by
  have ff := graph.1
  have factorOrd d a (da:Rd_entry_d d a F) := (vp_relative_first_ordinal Z graph da).1
  have factorPos d a (da:Rd_entry_d d a F) := (vp_relative_first_ordinal Z graph da).2
  have ultra := relative_martin_maximal Z real ad space law
  have cc := relative_martin_complete Z real dc space law
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  have zero d a (da : Rd_entry_d d a F) : M.mem z a := by
    obtain ⟨t,ta⟩ := factorPos d a da
    have ot := (factorOrd d a da).mem ta
    have oz : M.IsOrdinal z := Structure.IsOrdinal.of_no_members hz
    rcases KP.ordinal_trichotomy_l K oz ot with eq|lt|gt
    · exact eq.symm ▸ ta
    · exact (factorOrd d a da).transitive t ta z lt
    · exact (hz t gt).elim
  obtainₛ V,uv := ⟪⋃B⟫
  obtain ⟨d,dd⟩ := ultra.2.1 D ultra.1.2.1
  obtain ⟨a,aB,da⟩ := ff.2.2 d dd
  have zV := (uv z).mpr ⟨a,aB,zero d a da⟩
  obtain ⟨g,gf,read⟩ := fn0_constant_l K (A:=D) zV
  obtain ⟨X,secs⟩ := relative_sections_exist Z D F V
  have gx := (secs g).mpr ⟨gf,fun d a v da dv =>
    ((read d v).mp dv).2.symm ▸ zero d a da⟩
  obtain ⟨Q,quo⟩ := relative_quotient_exists Z U X
  obtain ⟨q,gq⟩ := relative_class_exists Z U X g
  have qQ := (quo q).mpr ⟨g,gx,gq⟩
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨h,hf,ho⟩ := vp_hc_quotient_surjected Z real ad idx space law secs quo ⟨q,qQ⟩
    (fun s sX y yR d degree => by
      obtain ⟨v,vV,dv⟩ := (fn0_function_l K ((secs s).mp sX).1).2.2 d
        ((space d).mpr ⟨y,yR,degree⟩)
      obtain ⟨a,aB,da⟩ := ff.2.2 d ((space d).mpr ⟨y,yR,degree⟩)
      obtain ⟨b,br,bl,decode⟩ := vp_first_graph_local_hc Z real hz idx yR degree graph da
        (((secs s).mp sX).2 d a v da dv)
      exact ⟨v,b,dv,br,bl,decode⟩)
  have ord g (gx : M.mem g X) d v (dv : Rd_entry_d d v g) : M.IsOrdinal v := by
    have gf := fn0_function_l K ((secs g).mp gx).1
    obtain ⟨a,_,da⟩ := ff.2.2 d (gf.input_mem_of_pairMember dv)
    exact (factorOrd d a da).mem (((secs g).mp gx).2 d a v da dv)
  obtain ⟨L,lin,orderLaw⟩ := relative_ordinal_order Z ultra secs quo ord
  have well := relative_ordinal_wellorder Z real.1 dc ultra cc secs quo lin orderLaw
  obtain ⟨δ,otp,_⟩ := ZF.wellOrderType_existsUnique Z J well
  obtain ⟨k,kb⟩ := otp.equinumerous Z J well
  obtain ⟨f,ff',read'⟩ := ZF.exists_compositionFunction Z J hf kb.1.1
  have onto : M.IsSetSurjectiveOnto J f R δ := fun a aa =>
    (kb.2 a aa).elim fun q hq => (ho q hq.1).elim fun r hr =>
      ⟨r,hr.1,(read' r a).mpr ⟨hr.1,q,hr.2,hq.2⟩⟩
  exact ⟨V,X,Q,L,δ,secs,quo,orderLaw,well,otp,
    surjected_ordinal_below_theta Z theta (otp.isOrdinal Z J well) ff' onto⟩

/-- The actual first local Hartogs ultraproduct has order type strictly
below Theta even when the ordinal code S is maximal. -/
theorem vp_first_local_hartogs_delta_bound {w R θ S:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (theta:Theta J R θ) :
    ∃ D U B F V X Q L δ,
      RelDegreeSpace R S D ∧ RelMartin R S D U ∧ VpFirstGraph Z S D B F ∧
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ := by
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨U,law⟩ := relative_martin_exists Z R S D
  obtain ⟨F,B,graph⟩ := vp_relative_first_graph Z (S:=S) (D:=D)
  obtain ⟨V,X,Q,L,δ,proof⟩ := vp_first_graph_delta_bound Z real ad dc theta space law graph
  exact ⟨D,U,B,F,V,X,Q,L,δ,space,law,graph,proof⟩

#print axioms vp_first_graph_delta_bound
#print axioms vp_first_local_hartogs_delta_bound
end UltimateL.HODSeat.RelativeDegree.Vopenka
