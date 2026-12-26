import ColumnVpAmbientCone
import ColumnVpODCountedSubset
import ColumnLocalComparison
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M N : Structure.{0}} (Z : M.Models ZF) (C : N.Models ZFC) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "W" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include C Z in
/-- A local Θ-Hartogs cutoff is genuinely countable in the ambient AD+DC
universe. No CH or GCH requirement. Countability is proved via the internal
power set of the local reals, not by claiming all ambient subsets are local. -/
theorem vp_ground_hartogs_countable {w R : M.Domain} {v B : N.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (br : Baire_d J v B) :
    ∃θ : N.Domain,N.IsHartogsNumber J θ B ∧
      ∃f,M.IsSetFunctionFromTo I f w (e.map θ)∧M.IsSetSurjectiveOnto I f w (e.map θ) := by
  obtain ⟨g,gf,go⟩ := ground_reals_enum Z C e real ad dc br
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W B
  obtain ⟨ρ,card,b,bj⟩ := ZFC.cardinal_rep_l J C P
  have oρ := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp card.1
  have bf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full bj.1.1
  have bo : M.IsSetSurjectiveOnto I (e.map b) (e.map ρ) (e.map P) := by
    intro y yp
    obtain ⟨y',yp',rfl⟩ := (e.full P y).mp yp
    obtain ⟨a,aρ,ay⟩ := bj.2 y' yp'
    exact ⟨e.map a,e.mem.mpr aρ,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ay⟩
  have sub X (xp : M.mem X (e.map P)) : M.MemberSubset X (e.map B) := by
    obtain ⟨X',xp',rfl⟩ := (e.full P X).mp xp
    exact (image_subset_iff_l e.map e.inj e.full).mpr ((pow X').mp xp')
  obtain ⟨o,oe⟩ := KP.exists_empty (ZF.modelsKP W)
  have op := (pow o).mpr (fun y hy=>(oe y hy).elim)
  obtain ⟨k,kf,ko⟩ := ordinal_enumerated_subsets_countable Z real ad dc gf go oρ bf bo sub ⟨e.map o,e.mem.mpr op⟩
  obtain ⟨θ,th⟩ := ZF.exists_hartogsNumber W J B
  have subθ : N.MemberSubset θ ρ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) th.1 card.1 with eq|lt|gt
    · exact eq ▸ fun _ h=>h
    · exact card.1.transitive.memberSubset lt
    · exfalso
      obtain ⟨f,fi⟩ := (th.2 ρ card.1).mp gt
      obtain ⟨b',bj'⟩ := ZF.exists_inverseBijection W J bj
      have bad := ZF.exists_compositionInjection W J bj'.1 fi
      have cant := ZF.cardinalLess_powerSet W J pow
      exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual W J cant.1 bad)
  obtain ⟨b',bj',_⟩ := ZF.exists_inverseBijectionWithPairs W J bj
  have b'f := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full bj'.1.1
  have b'o : M.IsSetSurjectiveOnto I (e.map b') (e.map P) (e.map ρ) := by
    intro y yp
    obtain ⟨y',yp',rfl⟩ := (e.full ρ y).mp yp
    obtain ⟨a,aP,ay⟩ := bj'.2 y' yp'
    exact ⟨e.map a,e.mem.mpr aP,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ay⟩
  obtain ⟨h,hf,hr⟩ := ZF.exists_compositionFunction Z I (fn0_function_l K kf) b'f
  have ho : M.IsSetSurjectiveOnto I h w (e.map ρ) := by
    intro a aρ
    obtain ⟨p,pP,pa⟩ := b'o a aρ
    obtain ⟨i,iw,ip⟩ := ko p pP
    exact ⟨i,iw,(hr i a).mpr ⟨iw,p,ip,pa⟩⟩
  have low := (image_subset_iff_l e.map e.inj e.full).mpr subθ
  have neθ : ∃a,N.mem a θ := by
    apply Classical.byContradiction
    intro no
    exact th.not_cardinalLessOrEqual (ZF.modelsKP W)
      (ZF.exists_inclusionInjection W J (fun a aθ=>(no ⟨a,aθ⟩).elim))
  obtain ⟨a,aθ⟩ := neθ
  let θM := e.map θ
  let aM := e.map a
  obtainₛ (point) f,ff,fr := ⟪i∈w ↦ y∈θM | ∃v,rd_entry0_sat_l(i,v,h)∧
    ((v∈θM∧y=v)∨(v∉θM∧y=aM))⟫ using I
  case value =>
    intro i iw
    obtain ⟨v,vρ,iv⟩ := hf.2.2 i iw
    by_cases vt : M.mem v (e.map θ)
    · refine ⟨v,vt,⟨v,iv,.inl ⟨vt,rfl⟩⟩,?_⟩
      rintro y ⟨t,it,hit⟩
      obtain rfl := hf.1.2 i v t iv it
      exact hit.elim (fun h=>h.2.symm) (fun h=>(h.1 vt).elim)
    · refine ⟨e.map a,e.mem.mpr aθ,⟨v,iv,.inr ⟨vt,rfl⟩⟩,?_⟩
      rintro y ⟨t,it,hit⟩
      obtain rfl := hf.1.2 i v t iv it
      exact hit.elim (fun h=>(vt h.1).elim) (fun h=>h.2.symm)
  refine ⟨θ,th,f,ff,?_⟩
  intro y yt
  obtain ⟨i,iw,iy⟩ := ho y (low y yt)
  exact ⟨i,iw,(fr i y).mpr ⟨iw,y,iy,.inl ⟨yt,rfl⟩⟩⟩

#print axioms vp_ground_hartogs_countable
end UltimateL.RouteCol

