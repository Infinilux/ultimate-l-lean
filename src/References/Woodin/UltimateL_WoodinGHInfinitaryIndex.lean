import UltimateL_WoodinGHInfinitarySurvival
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

variable {w α Q F ρ d h U ν E C B S root : M.Domain}

include Z in
private theorem upper (hw : M.IsOmega w) (oa : M.IsOrdinal α) (od : M.IsOrdinal d) :
    ∃ ν, M.IsInfiniteCardinal I w ν ∧ M.mem α ν ∧ M.mem d ν := by
  obtainₛ P,pp := ⟪{α,d}⟫
  obtainₛ L,ll := ⟪P ∪ {w}⟫
  have all : GhAllOrd (M:=M) L := by
    intro i il
    rcases (ll i).mp il with ip|rfl
    · rcases (pp i).mp ip with rfl|rfl
      · exact oa
      · exact od
    · exact hw.isOrdinal K
  obtain ⟨τ,ot,sub⟩ := gh_field_bound Z all
  obtain ⟨ν,cn,tn⟩ := ZF.exists_cardinalAbove Z I ot
  have inc : M.MemberSubset L ν := fun a al => cn.1.transitive τ tn a (sub a al)
  have wn := inc w ((ll w).mpr (.inr rfl))
  exact ⟨ν,⟨cn,ZF.exists_inclusionInjection Z I (cn.1.transitive.memberSubset wn)⟩,
    inc α ((ll α).mpr (.inl ((pp α).mpr (.inl rfl)))),
    inc d ((ll d).mpr (.inl ((pp d).mpr (.inr rfl))))⟩

theorem gh_word_bound (hw : M.IsOmega w) (oa : M.IsOrdinal α)
    (prod : M.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F) :
    ∃ ρ h, M.IsOrdinal ρ ∧ M.IsSetInjectionFromTo I h F ρ := by
  obtain ⟨ρ,inf,ar,_⟩ := upper Z hw oa oa
  obtain ⟨h,inj⟩ := ZF.fseq_bound_l I Z hw inf (ZF.infinite_product_l I Z hw inf inf.2
    (ZF.exists_inclusionInjection Z I (inf.1.1.transitive.memberSubset ar)) prod) fs
  exact ⟨ρ,h,inf.1.1,inj⟩

theorem gh_level_space (hw : M.IsOmega w) (ord : M.IsOrdinal ρ) (inj : M.IsSetInjectionFromTo I h F ρ)
    (od : M.IsOrdinal d) : ∃ U ν f, GhLevelSpace (M:=M) w F d U ∧ M.IsOrdinal ν ∧
      M.IsSetInjectionFromTo I f U ν := by
  obtain ⟨ν,inf,rn,dn⟩ := upper Z hw ord od
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (inf.1.1.transitive.memberSubset rn)
  obtainₛ P,pp := ⟪F × d⟫ using I
  obtainₛ U,pu := ⟪w × P⟫ using I
  obtain ⟨f,fi⟩ := ZF.infinite_product_l I Z hw inf inf.2 (ZF.infinite_product_l I Z hw inf
    (ZF.exists_compositionInjection Z I inj gi)
    (ZF.exists_inclusionInjection Z I (inf.1.1.transitive.memberSubset dn)) pp) pu
  refine ⟨U,ν,f,?_,inf.1.1,fi⟩
  intro a
  constructor
  · intro au
    obtain ⟨r,rw,p,hp,pr⟩ := (pu a).mp au
    obtain ⟨s,sf,i,id',si⟩ := (pp p).mp hp
    exact ⟨r,rw,s,sf,i,id',p,si,pr⟩
  · rintro ⟨r,rw,s,sf,i,id',p,si,pr⟩
    exact (pu a).mpr ⟨r,rw,p,(pp p).mpr ⟨s,sf,i,id',si⟩,pr⟩

/-- Relabel a graph by reversing a given injection into an ordinal. -/
theorem gh_index_graph (inj : M.IsSetInjectionFromTo I h U ν) (wf : Wf_rel_d U E)
    (labels : ∀ a s, M.mem a U → Rd_entry_d a s B → M.mem s S) (ru : M.mem root U) :
    ∃ X H L Y i, GhSmallDiagram (M:=M) ν S X H L Y ∧ M.mem i X ∧
      ∀ x V W, Bsem_d I U E C B x V → Bsem_d I X H L Y x W → (M.mem root V ↔ M.mem i W) := by
  obtainₛ P,pp := ⟪ν × U⟫ using I
  obtainₛ D,cd := ⟪p ∈ P | ∃ i ∈ ν, ∃ a ∈ U, kpair0_sat_l(p,i,a) ∧ rd_entry0_sat_l(a,i,h)⟫
  have rd i a : Rd_entry_d i a D ↔ Rd_entry_d a i h := by
    constructor
    · rintro ⟨p,pr,pd⟩
      obtain ⟨_,_,_,_,_,pr',ai⟩ := (cd p).mp pd
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
      exact ai
    · intro ai
      obtain ⟨p,pr⟩ := I.total i a
      have au := inj.1.input_mem_of_pairMember ai
      have iv := inj.1.output_mem_of_pairMember ai
      exact ⟨p,pr,(cd p).mpr ⟨(pp p).mpr ⟨i,iv,a,au,pr⟩,i,iv,a,au,pr,ai⟩⟩
  have bounds i a (ia : Rd_entry_d i a D) : M.mem i ν ∧ M.mem a U :=
    ⟨inj.1.output_mem_of_pairMember ((rd i a).mp ia),inj.1.input_mem_of_pairMember ((rd i a).mp ia)⟩
  have un i a b (ia : Rd_entry_d i a D) (ib : Rd_entry_d i b D) : a=b :=
    inj.2 a b i ((rd i a).mp ia) ((rd i b).mp ib)
  have total a (au : M.mem a U) : ∃ i, Rd_entry_d i a D := by
    obtain ⟨i,_,ai⟩ := inj.1.2.2 a au
    exact ⟨i,(rd i a).mpr ai⟩
  obtain ⟨X,H,L,Y,g,dx,ev⟩ := gh_infinitary_relabel Z (N:=C) wf labels bounds un
    (fun _ _ _ b bu _ => total b bu)
  obtain ⟨i,ir⟩ := total root ru
  exact ⟨X,H,L,Y,i,g,(dx i).mpr ⟨root,ir⟩,fun x V W v w' => (ev x V W v w' i root ir).symm⟩

end UltimateL.Intro.RankMarker
