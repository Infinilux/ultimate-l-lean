import UBRelativeOrdinalWF
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

theorem surjected_ordinal_below_theta {R θ α f : M.Domain}
    (theta : Theta J R θ) (oa : M.IsOrdinal α)
    (ff : M.IsSetFunctionFromTo J f R α) (onto : M.IsSetSurjectiveOnto J f R α) :
    M.mem α θ := by
  rcases KP.ordinal_trichotomy_l K oa theta.1 with eq|low|big
  · exact (theta.2.1.2 ⟨f,eq ▸ ff,eq ▸ onto⟩).elim
  · exact low
  · obtain ⟨z,zθ⟩ := theta.2.1.1
    obtainₛ (point) g,gf,read := ⟪a ∈ α ↦ b ∈ θ | (a ∈ θ ∧ b = a) ∨ (a ∉ θ ∧ b = z)⟫ using J
    case value =>
      intro a aa
      by_cases at' : M.mem a θ
      · exact ⟨a,at',.inl ⟨at',rfl⟩,fun b h => h.elim (fun h => h.2.symm) (fun no => (no.1 at').elim)⟩
      · exact ⟨z,zθ,.inr ⟨at',rfl⟩,fun b h => h.elim (fun yes => (at' yes.1).elim) (fun h => h.2.symm)⟩
    have go : M.IsSetSurjectiveOnto J g α θ := fun a aθ =>
      ⟨a,oa.transitive θ big a aθ,(read a a).mpr ⟨oa.transitive θ big a aθ,.inl ⟨aθ,rfl⟩⟩⟩
    obtain ⟨h,hf,law⟩ := ZF.exists_compositionFunction Z J ff gf
    exact (theta.2.1.2 ⟨h,hf,fun b bθ => (go b bθ).elim fun a ha =>
      (onto a ha.1).elim fun r hr => ⟨r,hr.1,(law r b).mpr ⟨hr.1,a,hr.2,ha.2⟩⟩⟩).elim

/-- Real bounded ordinal ultraproduct from its actual sections. The
ordinal obtained is the order type below the given factor cutoff. -/
theorem relative_ordinal_ultraproduct_bound {w R θ S P D U F G B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (ordP : ∀ a,M.mem a P → M.IsOrdinal a)
    (ff : M.IsSetFunctionFromTo J F D B)
    (factorOrd : ∀ d a,Rd_entry_d d a F → M.IsOrdinal a)
    (factorPos : ∀ d a,Rd_entry_d d a F → ∃ t,M.mem t a)
    (sub : M.MemberSubset G R) (positive : RelPositive R S G)
    (loc : ∀ x,M.mem x G → ∃ e,RelEnumWitness Z w R S P F x e) :
    ∃ V X Q L δ,
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ := by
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
  obtain ⟨E,Y,enum,good⟩ := relative_uniform_enumeration Z real ordP sub loc
  obtain ⟨h,hf,ho⟩ := relative_quotient_surjected Z real ad space law cc sub positive enum good ff.1 secs quo ⟨q,qQ⟩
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

#print axioms relative_ordinal_ultraproduct_bound
end UltimateL.HODSeat.RelativeDegree
