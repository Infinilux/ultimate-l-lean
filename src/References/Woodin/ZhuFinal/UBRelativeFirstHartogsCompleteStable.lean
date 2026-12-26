import UBRelativeFirstHartogsGraphImage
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
theorem vp_first_graph_delta_data {w R θ S D U B F:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (theta:Theta J R θ)
    (space:RelDegreeSpace R S D) (law:RelMartin R S D U)
    (graph:VpFirstGraph Z S D B F) :
    ∃ V X Q L δ z,
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ ∧
      M.mem z V ∧ (∀ d a,Entry_d M d a F→M.mem z a) := by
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
  exact ⟨V,X,Q,L,δ,z,secs,quo,orderLaw,well,otp,
    surjected_ordinal_below_theta Z theta (otp.isOrdinal Z J well) ff' onto,zV,zero⟩


/-- Actual stable first-Hartogs rank with internally built degree space,
ultrafilters, local graph, complete section spaces and order tables.
No nonmaximal-code assumption, and every ordinal in the larger model
is in the range of the old full map. -/
theorem vp_first_hartogs_stable_complete {N:Structure.{0}} (W:N.Models ZF) (e:FullMap N M)
    {w R S θ:N.Domain}
    (ords:∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (real:Baire_d (kp_pair_l (ZF.modelsKP W)) w R)
    (upper:Baire_d J (e.map w) (e.map R))
    (ad:AD_d (kp_pair_l (ZF.modelsKP W))) (dc:Dc_d (kp_pair_l (ZF.modelsKP W)) w)
    (theta:Theta (kp_pair_l (ZF.modelsKP W)) R θ) (ad':AD_d J) :
    ∃ D U B F V X δ k,RelDegreeSpace R S D ∧ RelMartin R S D U ∧ VpFirstGraph W S D B F ∧
      RelSectionSet D F V X ∧ RelBoundedRank W X U δ k ∧ N.mem δ θ ∧
      VpFirstGraph Z (e.map S) (e.map D) (e.map B) (e.map F) ∧
      ∃ U' X' k',RelMartin (e.map R) (e.map S) (e.map D) U' ∧
      RelSectionSet (e.map D) (e.map F) (e.map V) X' ∧
      RelBoundedRank Z X' U' (e.map δ) k' := by
  obtain ⟨D,space⟩ := relative_degree_space W R S
  obtain ⟨U,law⟩ := relative_martin_exists W R S D
  obtain ⟨F,B,graph⟩ := vp_relative_first_graph W (S:=S) (D:=D)
  obtain ⟨V,X,Q,L,δ,z,secs,quo,order,well,otp,below,zV,zero⟩ :=
    vp_first_graph_delta_data W real ad dc theta space law graph
  have ultra := relative_martin_maximal W real ad space law
  obtain ⟨k,rank⟩ := relative_bounded_rank_table W ultra secs quo order well otp
  obtain ⟨U',X',k',law',secs',rank'⟩ := vp_actual_outer_first_rank Z W e ords real upper ad'
    space law graph secs rank zero zV
  exact ⟨D,U,B,F,V,X,δ,k,space,law,graph,secs,rank,below,
    vp_first_graph_image Z W e ords graph,U',X',k',law',secs',rank'⟩

#print axioms vp_first_graph_delta_data
#print axioms vp_first_hartogs_stable_complete
end UltimateL.HODSeat.RelativeDegree.Vopenka
