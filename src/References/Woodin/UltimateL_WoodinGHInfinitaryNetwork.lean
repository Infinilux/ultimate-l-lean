import UltimateL_WoodinGHInfinitaryHeight

/-! A two-layer Boolean diagram. At level i the zero tag asserts survival
and the one tag asserts the absence of a surviving child. The one tag at
the final level is reserved for the open incompatibility test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

variable {w Q F T S d Λ z o U a b s t i j E N₀ B : M.Domain}

def GhLevelSpace (w F d U : M.Domain) : Prop :=
  ∀ a, M.mem a U ↔ ∃ r, M.mem r w ∧ ∃ s, M.mem s F ∧ ∃ i, M.mem i d ∧ GhLev (M:=M) a r s i

include Z in
theorem gh_level_exists (r s i : M.Domain) : ∃ a, GhLev (M:=M) a r s i := by
  obtain ⟨p,pr⟩ := I.total s i
  obtain ⟨a,ar⟩ := I.total r p
  exact ⟨a,p,pr,ar⟩

theorem gh_lev_unique {r r' : M.Domain} (p : GhLev (M:=M) a r s i) (q : GhLev (M:=M) a r' t j) :
    r=r' ∧ s=t ∧ i=j := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨_,h',k'⟩ := q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
  exact ⟨rfl,kpair_injective_l M h h'⟩

theorem gh_lev_bounds (space : GhLevelSpace (M:=M) w F d U) {r} (au : M.mem a U)
    (p : GhLev (M:=M) a r s i) : M.mem r w ∧ M.mem s F ∧ M.mem i d := by
  obtain ⟨_,rw,_,sf,_,id',h⟩ := (space a).mp au
  obtain ⟨rfl,rfl,rfl⟩ := gh_lev_unique p h
  exact ⟨rw,sf,id'⟩

set_predicate GhLevLink / ghLevLink_m (w Q z o Λ b a) in M using Z.1 :=
  ⟪(∃ s i j, GhLev(a,z,s,i) ∧ GhLev(b,o,s,j) ∧ (Formula.satisfies_extensionalEq_iff_eq(j,Λ) ∨ j ∈ i)) ∨
    (∃ s t i, GhLev(a,o,s,i) ∧ GhLev(b,z,t,i) ∧ i ∈ Λ ∧ Tb_step_d(w,Q,s,t))⟫

set_predicate GhLevNeg / ghLevNeg_m (z o Λ a) in M :=
  ⟪(∃ s i, GhLev(a,z,s,i)) ∨ (∃ s, ∃ i ∈ Λ, GhLev(a,o,s,i))⟫

set_predicate GhLevLit / ghLevLit_m (w Q T o Λ a v) in M using Z.1 :=
  ⟪∃ s, GhLev(a,o,s,Λ) ∧ GhMismatch(w,Q,T,s,v)⟫

structure GhLevelDiagram (w Q F T S d Λ z o U E N₀ B : M.Domain) : Prop where
  space : GhLevelSpace (M:=M) w F d U
  edge : ∀ b a, Rd_entry_d b a E ↔ M.mem b U ∧ M.mem a U ∧ GhLevLink (M:=M) w Q z o Λ b a
  neg : ∀ a, M.mem a N₀ ↔ M.mem a U ∧ GhLevNeg (M:=M) z o Λ a
  lit : ∀ a v, Rd_entry_d a v B ↔ M.mem a U ∧ M.mem v S ∧ GhLevLit (M:=M) w Q T o Λ a v

include Z in
theorem gh_level_diagram (w Q T S Λ z o : M.Domain) (space : GhLevelSpace (M:=M) w F d U) :
    ∃ E N₀ B, GhLevelDiagram (M:=M) w Q F T S d Λ z o U E N₀ B := by
  obtainₛ E,_rel,edge := ⟪b,a ∈ U | GhLevLink(w,Q,z,o,Λ,b,a)⟫ using I
  obtainₛ N',neg := ⟪a ∈ U | GhLevNeg(z,o,Λ,a)⟫
  obtainₛ P,pp := ⟪U × S⟫ using I
  obtainₛ B,cb := ⟪p ∈ P | ∃ a ∈ U, ∃ v ∈ S, kpair0_sat_l(p,a,v) ∧ GhLevLit(w,Q,T,o,Λ,a,v)⟫
  refine ⟨E,N',B,space,edge,neg,?_⟩
  intro a v
  constructor
  · rintro ⟨p,pr,pb⟩
    obtain ⟨_,_,au,_,vs,pr',lit⟩ := (cb p).mp pb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
    exact ⟨au,vs,lit⟩
  · rintro ⟨au,vs,lit⟩
    obtain ⟨p,pr⟩ := I.total a v
    exact ⟨p,pr,(cb p).mpr ⟨(pp p).mpr ⟨a,au,v,vs,pr⟩,a,au,v,vs,pr,lit⟩⟩

variable (g : GhLevelDiagram (M:=M) w Q F T S d Λ z o U E N₀ B) (ne : z≠o)

include Z g ne in
theorem gh_terminal_no_edge (p : GhLev (M:=M) a o s Λ) (ba : Rd_entry_d b a E) : False := by
  rcases ((g.edge b a).mp ba).2.2 with ⟨_,_,_,h,_⟩|⟨_,_,_,h,_,il,_⟩
  · exact ne (gh_lev_unique h p).1
  · exact KP.mem_irrefl_d K Λ ((gh_lev_unique h p).2.2 ▸ il)

include Z g ne in
theorem gh_level_wf (od : M.IsOrdinal d) : Wf_rel_d U E := by
  classical
  intro Y yu nonempty
  apply Classical.byContradiction
  intro no
  have down a (ay : M.mem a Y) : ∃ b, M.mem b Y ∧ Rd_entry_d b a E :=
    Classical.byContradiction fun n => no ⟨a,ay,fun b by' ba => n ⟨b,by',ba⟩⟩
  have left a s i (ay : M.mem a Y) (p : GhLev (M:=M) a z s i) :
      ∃ t j b, M.mem j i ∧ M.mem b Y ∧ GhLev (M:=M) b z t j := by
    obtain ⟨c,cy,ca⟩ := down a ay
    rcases ((g.edge c a).mp ca).2.2 with ⟨_,_,j,h,k,lt⟩|⟨_,_,_,h,_⟩
    · obtain ⟨_,rfl,rfl⟩ := gh_lev_unique p h
      obtain ⟨b,by',bc⟩ := down c cy
      have ji := lt.resolve_left fun eq => gh_terminal_no_edge Z g ne (eq ▸ k) bc
      rcases ((g.edge b c).mp bc).2.2 with ⟨_,_,_,u,_⟩|⟨_,t,_,u,v,_⟩
      · exact (ne (gh_lev_unique u k).1).elim
      · obtain ⟨_,_,rfl⟩ := gh_lev_unique k u
        exact ⟨t,j,b,ji,by',v⟩
    · exact (ne (gh_lev_unique p h).1).elim
  obtainₛ A,ca := ⟪i ∈ d | ∃ a ∈ Y, ∃ s, GhLev(a,z,s,i)⟫
  have put a s i (ay : M.mem a Y) (p : GhLev (M:=M) a z s i) : M.mem i A :=
    (ca i).mpr ⟨(gh_lev_bounds g.space (yu a ay) p).2.2,a,ay,s,p⟩
  have ex : ∃ i, M.mem i A := by
    obtain ⟨a,ay⟩ := nonempty
    obtain ⟨b,by',ba⟩ := down a ay
    rcases ((g.edge b a).mp ba).2.2 with ⟨s,i,_,h,_⟩|⟨_,t,i,_,k,_⟩
    · exact ⟨i,put a s i ay h⟩
    · exact ⟨i,put b t i by' k⟩
  obtain ⟨i,ia,min⟩ := od.least_eq_l Z.1 (fun j ja => ((ca j).mp ja).1) ex
  obtain ⟨id',a,ay,s,p⟩ := (ca i).mp ia
  obtain ⟨t,j,b,ji,by',q⟩ := left a s i ay p
  rcases min j (put b t j by' q) with eq|ij
  · exact KP.mem_irrefl_d K i (eq ▸ ji)
  · exact KP.mem_irrefl_d K i ((od.mem id').transitive j ji i ij)

#print axioms gh_level_wf
end UltimateL.Intro.RankMarker
