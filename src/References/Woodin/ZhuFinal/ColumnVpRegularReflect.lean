import ColumnVpHODPowerBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {N H : Structure.{0}} (V : N.Models ZF) (W : H.Models ZF) (j : FullMap N H)
local_alias "K" => ZF.modelsKP V
local_alias "L" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l L
include V W in
theorem vp_regular_full_reflect {δ : N.Domain} (reg : H.IsRegularCardinal J (j.map δ)) :
    N.IsRegularCardinal I δ := by
  have limitF := reg.isLimitOrdinal
  have limit : N.IsLimitOrdinal δ := by
    refine ⟨image_ordinal_reflect_l j.map j.inj j.full W.1 limitF.1,?_,?_⟩
    · obtain ⟨x,hx⟩ := limitF.2.1
      obtain ⟨a,ha,_⟩ := (j.full δ x).mp hx
      exact ⟨a,ha⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := limitF.2.2 (j.map x) (j.mem.mpr hx)
      obtain ⟨a,ha,rfl⟩ := (j.full δ y).mp hy
      exact ⟨a,ha,j.mem.mp hxy⟩
  have forbid (μ : N.Domain) (hμ : N.mem μ δ) (g : N.Domain) (cofinal : N.IsCofinalOrdinalSequence I g μ δ) : False := by
    have fn := image_function_l (hEN:=W.1) (hPN:=KP.exists_pair L) j.map j.inj j.full cofinal.isSetFunctionFromTo
    let ent := image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) W.1
    let vals : H.IsOrdinalValuedSequence J (j.map g) (j.map μ) :=
      ⟨⟨image_ordinal_l j.map j.inj j.full V.1 (fun _=>KP.mem_minimal_exists_d L) cofinal.2.1.1.1.1,fn.1,fn.2.1⟩,
        fun _ _ _ hx=>limitF.1.mem (fn.output_mem_of_pairMember hx)⟩
    obtain ⟨Q,range,union⟩ := cofinal.2.2.1.2.2
    have rangeF : H.IsRangeOf J (j.map Q) (j.map g) := by
      intro y
      constructor
      · intro hy
        obtain ⟨v,hv,rfl⟩ := (j.full Q y).mp hy
        obtain ⟨x,hx⟩ := (range v).mp hv
        exact ⟨j.map x,(ent x v g).mp hx⟩
      · rintro ⟨x,xy⟩
        obtain ⟨u,v,uv,_,rfl⟩ := (image_entries_l j.map j.full cofinal.isSetFunctionFromTo.1.1 x y).mp xy
        exact j.mem.mpr ((range v).mpr ⟨u,uv⟩)
    have cof := image_cofinal_subset_l j.map j.inj j.full V.1 (fun _=>KP.mem_minimal_exists_d L) (cofinal.range_isCofinalSubset V.1 range)
    have cf : H.IsCofinalOrdinalSequence J (j.map g) (j.map μ) (j.map δ) := by
      refine ⟨limitF,⟨vals,?_⟩,⟨limitF.1,vals,j.map Q,rangeF,cof.2.2⟩,fun _ _ _ hx=>fn.output_mem_of_pairMember hx⟩
      intro i hi i' hi' ii y y' iy iy'
      obtain ⟨i,hi₀,rfl⟩ := (j.full μ i).mp hi
      obtain ⟨i',hi₁,rfl⟩ := (j.full μ i').mp hi'
      obtain ⟨y,_,rfl⟩ := (j.full δ y).mp (fn.output_mem_of_pairMember iy)
      obtain ⟨y',_,rfl⟩ := (j.full δ y').mp (fn.output_mem_of_pairMember iy')
      exact j.mem.mpr (cofinal.2.1.2 i hi₀ i' hi₁ (j.mem.mp ii) y y' ((ent ..).mpr iy) ((ent ..).mpr iy'))
    rcases reg.2.2 (j.map μ) ⟨j.map g,cf⟩ with eq|less
    · exact KP.mem_irrefl_d K δ (j.inj eq ▸ hμ)
    · exact KP.mem_irrefl_d K μ ((limit.1.mem hμ).transitive δ (j.mem.mp less) μ hμ)
  refine ⟨⟨limit.1,?_⟩,limit.hasCofinalOrdinalSequence_self V I,?_⟩
  · rintro μ hμ ⟨g,bj⟩
    have inj := image_injection_l (hEM:=V.1) (hPM:=KP.exists_pair K) (hEN:=W.1) (hPN:=KP.exists_pair L)
      j.map j.inj j.full bj.1
    have onto : H.IsSetSurjectiveOnto J (j.map g) (j.map μ) (j.map δ) := by
      intro x xd
      obtain ⟨x',xd',rfl⟩ := (j.full δ x).mp xd
      obtain ⟨y,ym,yx⟩ := bj.2 x' xd'
      exact ⟨j.map y,j.mem.mpr ym,(image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) W.1 ..).mp yx⟩
    exact reg.1.2 (j.map μ) (j.mem.mpr hμ) ⟨j.map g,inj,onto⟩
  · rintro μ ⟨g,hg⟩
    rcases limit.1.trichotomy V.1 hg.2.1.1.1.1 (KP.difference_exists_d K) (KP.intersection_exists_d K δ μ) with eq|mul|lmu
    · exact Or.inl (V.1.eq_of_same_members _ _ eq)
    · exact Or.inr mul
    · exact (forbid μ lmu g hg).elim
#print axioms vp_regular_full_reflect
end UltimateL.RouteCol

