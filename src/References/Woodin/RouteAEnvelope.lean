import YesMetaZFC.SetTheory.InnerModel.Relative.Hierarchy
import YesMetaZFC.SetTheory.InnerModel.Separation.Bounded
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory InnerModel InnerModel.Relative Internal Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
include Z
/- First two local facts are recompiled copies from cff81c52, GHLimitRud. -/
private theorem limit_pair_enclosure {β S a b X Y : M.Domain}
    (lim : M.IsLimitOrdinal β) (aβ : M.mem a β) (bβ : M.mem b β)
    (hX : Relative.Ja_value_d S a X) (hY : Relative.Ja_value_d S b Y) :
    ∃ c U, M.mem c β ∧ Relative.Ja_value_d S c U ∧
      M.MemberSubset X U ∧ M.MemberSubset Y U := by
  let K := ZF.models_kpi_l Z
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem aβ) (lim.1.mem bβ) with h | h | h
  · subst b
    have eq := ja_value_unique_l S K hX hY
    exact ⟨a,X,aβ,hX,(fun _ => id),fun y h => eq.symm ▸ h⟩
  · exact ⟨b,Y,bβ,hY,ja_mono_l S K (fun u hu => (lim.1.mem bβ).transitive a h u hu) hX hY,(fun _ => id)⟩
  · exact ⟨a,X,aβ,hX,(fun _ => id),ja_mono_l S K (fun u hu => (lim.1.mem aβ).transitive b h u hu) hY hX⟩

/-- A nonzero limit in the plain transitive-seed hierarchy is
rudimentarily closed. This is the plain Relative.Ja construction,
not the predicate hierarchy with a similarly named closure theorem. -/
theorem plain_jensen_limit_rud {β S B : M.Domain}
    (lim : M.IsLimitOrdinal β) (lev : Ja_d (M := M) S β B) : Rd_closed_d B := by
  let K := ZF.models_kpi_l Z
  intro op x y z xB yB zB a ha
  obtain ⟨i,iβ,I0,hI,xI⟩ := (ja_limit_l S K lim lev.2 x).mp xB
  obtain ⟨j,jβ,J0,hJ,yJ⟩ := (ja_limit_l S K lim lev.2 y).mp yB
  obtain ⟨k,kβ,K0,hK,zK⟩ := (ja_limit_l S K lim lev.2 z).mp zB
  obtain ⟨l,L0,lβ,hL,IL,JL⟩ := limit_pair_enclosure Z lim iβ jβ hI hJ
  obtain ⟨d,D,dβ,hD,LD,KD⟩ := limit_pair_enclosure Z lim lβ kβ hL hK
  obtain ⟨E,hE⟩ := jh_step_exists_l K D
  have L := jh_step_spec_l K hE
  have ae := L.1 op x y z (L.2.1 x (LD x (IL x xI))) (L.2.1 y (LD y (JL y yJ)))
    (L.2.1 z (KD z zK)) a ha
  exact (ja_equation_l S K lev.2 a).mpr (.inr ⟨d,dβ,D,hD,E,hE,ae⟩)


/-- Cross-values are the *output* of the native Ready tests. Any fixed
finite certificate in U has a true transitive rudimentary envelope IN U. -/
theorem local_envelope {S w β U : M.Domain} (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (lev : Ja_d S β U) (wlim : M.IsLimitOrdinal w)
    (wb : M.mem w β)
    (cross : ∀ B, M.mem B U → ∀ a, M.mem a β → ∃ C, M.mem C U ∧ Ja_value_d B a C)
    (L : List M.Domain) (inU : ∀ y ∈ L, M.mem y U) :
    ∃ C, M.mem C U ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧ ∀ y ∈ L, M.mem y C := by
  let k := ZF.models_kpi_l Z
  have finiteBound (B : List M.Domain) (hh : ∀ y ∈ B, M.mem y U) :
      ∃ i D, M.mem i β ∧ Ja_value_d S i D ∧ ∀ y ∈ B, M.mem y D := by
    induction B with
    | nil =>
      obtain ⟨i,ib⟩ := lim.2.1
      obtain ⟨D,dt⟩ := ja_value_exists_l S k i
      exact ⟨i,D,ib,dt,by simp⟩
    | cons x L ih =>
      obtain ⟨j,D,jb,jd,dL⟩ := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
      obtain ⟨i,ib,B,it,xB⟩ := (ja_limit_l S k lim lev.2 x).mp (hh x (.head _))
      obtain ⟨e,F,eb,fe,be,de⟩ := limit_pair_enclosure Z lim ib jb it jd
      exact ⟨e,F,eb,fe,fun y hy => (List.mem_cons.mp hy).elim
        (fun h => h ▸ be x xB) (fun h => de y (dL y h))⟩
  obtain ⟨i,D,ib,ld,objs⟩ := finiteBound L inU
  obtain ⟨C,cu,lc⟩ := cross D (ja_mem_l S k ib ld lev.2) w wb
  exact ⟨C,cu,ja_transitive_l D k (ja_transitive_l S k trS ld) lc,
    plain_jensen_limit_rud Z wlim ⟨wlim.1,lc⟩,fun y hy => ja_seed_l D k lc y (objs y hy)⟩

#print axioms local_envelope
end UltimateL.RouteA
