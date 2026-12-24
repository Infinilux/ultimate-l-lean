import RouteATaskMenu
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KI" => ZF.models_kpi_l Z

/-- The actual N-set-coded cells J_omega(J_b(i)(S)), each a proper
member of the source U. A finite list is covered by ONE cell. -/
theorem occupied_cofinal_cells {β S U w b R : M.Domain} (rS : M.mem R S) (lim : M.IsLimitOrdinal β)
    (up : Ja_d S β U) (trS : M.TransitiveSet S) (wl : M.IsLimitOrdinal w)
    (wb : M.mem w β) (ord : ∀ a, M.mem a β ↔ M.mem a U ∧ M.IsOrdinal a)
    (cross : ∀ B, M.mem B U → ∀ i, M.mem i β → ∃ V, M.mem V U ∧ Ja_value_d B i V)
    (bf : M.IsSetFunctionFromTo J b w β)
    (cof : ∀ a, M.mem a β → ∃ i c, M.mem i w ∧ Rd_entry_d i c b ∧ M.mem a c) :
    ∃ Cs, M.IsSetFunctionFromTo J Cs w U ∧
      (∀ i C, Rd_entry_d i C Cs → M.TransitiveSet C ∧ Rd_closed_d C ∧
        ∃ e B, M.mem e β ∧ M.mem e U ∧ (∃ t,M.mem t e) ∧ M.mem B U ∧
          Ja_d S e B ∧ M.mem C B ∧ M.MemberSubset C B) ∧
      (∀ i C, Rd_entry_d i C Cs → M.mem R C) ∧
      ∀ L : List M.Domain, (∀ y ∈ L, M.mem y U) →
        ∃ i C, Rd_entry_d i C Cs ∧ ∀ y ∈ L, M.mem y C := by
  obtainₛ (point) Cs,cs,read := ⟪i ∈ w ↦ C ∈ U | ∃ c B,
    rd_entry0_sat_l(i,c,b) ∧ Relative.ja_value_sat_l(S,c,B) ∧ Relative.ja_value_sat_l(B,w,C)⟫ using J
  case value =>
    intro i iw
    obtain ⟨c,cb,ic⟩ := bf.2.2 i iw
    obtain ⟨B,jb⟩ := ja_value_exists_l S KI c
    obtain ⟨C,cu,jc⟩ := cross B (ja_mem_l S KI cb jb up.2) w wb
    refine ⟨C,cu,⟨c,B,ic,jb,jc⟩,?_⟩
    rintro D ⟨c',B',ic',jb',jd⟩
    obtain rfl := bf.1.2 i c c' ic ic'
    obtain rfl := ja_value_unique_l S KI jb jb'
    exact ja_value_unique_l B KI jc jd
  have trC {i C} (ic : Rd_entry_d i C Cs) : M.TransitiveSet C ∧ Rd_closed_d C := by
    obtain ⟨_,c,B,_,jb,jc⟩ := (read i C).mp ic
    exact ⟨ja_transitive_l B KI (ja_transitive_l S KI trS jb) jc,
      plain_jensen_limit_rud Z wl ⟨wl.1,jc⟩⟩
  refine ⟨Cs,cs,?_,?_,?_⟩
  · intro i C ic
    obtain ⟨c,cb,B,jb,cB⟩ := (ja_limit_l S KI lim up.2 C).mp (cs.output_mem_of_pairMember ic)
    obtain ⟨e,eb,ce⟩ := lim.2.2 c cb
    obtain ⟨B',jb'⟩ := ja_value_exists_l S KI e
    have cB' := ja_mono_l S KI ((lim.1.mem eb).transitive.memberSubset ce) jb jb' C cB
    exact ⟨(trC ic).1,(trC ic).2,e,B',eb,((ord e).mp eb).1,⟨c,ce⟩,
      ja_mem_l S KI eb jb' up.2,⟨lim.1.mem eb,jb'⟩,cB',(ja_transitive_l S KI trS jb') C cB'⟩
  · intro i C ic
    obtain ⟨_,c,B,_,jb,jc⟩ := (read i C).mp ic
    exact ja_seed_l B KI jc R (ja_seed_l S KI jb R rS)
  · intro L hu
    obtain ⟨E,eu,_,_,all⟩ := local_envelope Z lim trS up wl wb cross L hu
    obtain ⟨a,ab,A,ja,ea⟩ := (ja_limit_l S KI lim up.2 E).mp eu
    obtain ⟨i,c,iw,ib,ac⟩ := cof a ab
    obtain ⟨C,_,ic⟩ := cs.2.2 i iw
    obtain ⟨_,c',B,ic',jb,jc⟩ := (read i C).mp ic
    obtain rfl := bf.1.2 i c c' ib ic'
    have eb := ja_mono_l S KI ((lim.1.mem (bf.output_mem_of_pairMember ib)).transitive.memberSubset ac)
      ja jb E ea
    have eC := ja_seed_l B KI jc E eb
    exact ⟨i,C,ic,fun y hy => (trC ic).1 E eC y (all y hy)⟩
#print axioms occupied_cofinal_cells
end UltimateL.RouteA
