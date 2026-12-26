import UBDerivedLevyBoundedQuotients
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
theorem vp_native_stage_commute {ω lam α β X P R Y₀ C S Y₁ D V:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam) (oa:W.IsOrdinal α)
    (sub:W.MemberSubset α β)
    (full:Levy Z ω lam X P R) (small:Levy Z ω α Y₀ C S) (large:Levy Z ω β Y₁ D V)
    {g:W.Domain→Prop} (generic:Generic_d W P R P g)
    (i:FullMap (extension_l W Z C S C (fun p=>W.mem p C∧g p)) (extension_l W Z P R P g))
    (j:FullMap (extension_l W Z D V D (fun p=>W.mem p D∧g p)) (extension_l W Z P R P g))
    (ikeep:∀ τ y,Qval_d W C S C (fun p=>W.mem p C∧g p) τ y→Qval_d W P R P g τ (i.map y))
    (jkeep:∀ τ y,Qval_d W D V D (fun p=>W.mem p D∧g p) τ y→Qval_d W P R P g τ (j.map y))
    (lg:Generic_d W D V D (fun p=>W.mem p D∧g p)) :
    ∃ k:FullMap (extension_l W Z C S C (fun p=>W.mem p C∧g p))
        (extension_l W Z D V D (fun p=>W.mem p D∧g p)),
      (∀ τ y,Qval_d W C S C (fun p=>W.mem p C∧g p) τ y→Qval_d W D V D (fun p=>W.mem p D∧g p) τ (k.map y))∧
      ∀ y,j.map (k.map y)=i.map y := by
  -- Keep the existing public parameter for compatibility.
  have _ := full
  have _ := generic
  have _ := ol
  have eq : (fun p=>W.mem p C∧W.mem p D∧g p)=(fun p=>W.mem p C∧g p) :=
    funext fun p=>propext ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,vp_levy_sub_condition CW sub large small h.1,h.2⟩⟩
  have data := vp_native_stage_extension CW hw oa sub large small lg
  rw [eq] at data
  obtain ⟨sg,k,keep,ground⟩ := data
  refine ⟨k,keep,fun y=>?_⟩
  obtain ⟨τ,_,τy⟩ := value_name_l y
  exact qval_unique_l (jkeep τ _ (keep τ y τy)) (ikeep τ y τy)

include CW in
/-- Two ordinal-tree parameters and reals from possibly different
bounded stages move together to one actual larger stage; the maps
commute literally with evaluation in the full collapse quotient. -/
theorem vp_native_common_stage {ω lam α β X P R Y₀ C S Y₁ D V:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam) (αl:W.mem α lam) (βl:W.mem β lam)
    (full:Levy Z ω lam X P R) (small:Levy Z ω α Y₀ C S) (other:Levy Z ω β Y₁ D V)
    {g:W.Domain→Prop} (generic:Generic_d W P R P g)
    (i:FullMap (extension_l W Z C S C (fun p=>W.mem p C∧g p)) (extension_l W Z P R P g))
    (j:FullMap (extension_l W Z D V D (fun p=>W.mem p D∧g p)) (extension_l W Z P R P g))
    (ikeep:∀ τ y,Qval_d W C S C (fun p=>W.mem p C∧g p) τ y→Qval_d W P R P g τ (i.map y))
    (jkeep:∀ τ y,Qval_d W D V D (fun p=>W.mem p D∧g p) τ y→Qval_d W P R P g τ (j.map y)) :
    ∃ γ Y₂ B L,W.mem γ lam∧Levy Z ω γ Y₂ B L∧
      let H := fun p=>W.mem p B∧g p
      let Z₀ := extension_l W Z B L B H
      ∃ _bg:Generic_d W B L B H,∃ s:FullMap Z₀ (extension_l W Z P R P g),
        ∃ k:FullMap (extension_l W Z C S C (fun p=>W.mem p C∧g p)) Z₀,
          ∃ l:FullMap (extension_l W Z D V D (fun p=>W.mem p D∧g p)) Z₀,
            (∀ a,s.map (k.map a)=i.map a)∧(∀ a,s.map (l.map a)=j.map a) := by
  have oa := ol.mem αl
  have ob := ol.mem βl
  have data : ∃ γ,W.mem γ lam∧W.IsOrdinal γ∧W.MemberSubset α γ∧W.MemberSubset β γ := by
    rcases KP.ordinal_trichotomy_l K oa ob with eq|lt|gt
    · exact ⟨β,βl,ob,fun a aα=>eq ▸ aα,fun _ h=>h⟩
    · exact ⟨β,βl,ob,ob.transitive.memberSubset lt,fun _ h=>h⟩
    · exact ⟨α,αl,oa,fun _ h=>h,oa.transitive.memberSubset gt⟩
  obtain ⟨γ,γl,og,αγ,βγ⟩ := data
  obtain ⟨Y₂,B,L,large⟩ := levy_exists Z ω γ
  obtain ⟨bg,s,skeep,sground⟩ := vp_native_stage_extension CW hw og (ol.transitive.memberSubset γl) full large generic
  obtain ⟨k,kkeep,kcomm⟩ := vp_native_stage_commute CW hw ol oa αγ full small large generic i s ikeep skeep bg
  obtain ⟨l,lkeep,lcomm⟩ := vp_native_stage_commute CW hw ol ob βγ full other large generic j s jkeep skeep bg
  exact ⟨γ,Y₂,B,L,γl,large,bg,s,k,l,kcomm,lcomm⟩

#print axioms vp_native_stage_commute
#print axioms vp_native_common_stage
end UltimateL.HODSeat.RelativeDegree.Vopenka
