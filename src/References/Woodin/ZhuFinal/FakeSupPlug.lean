import FakeSupRank
import UltimateL_Intro_Shift
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

/-- The actual real obtained by taking the first n digits of y and
appending the complete tail t. n is internal, not a host natural. -/
set_predicate GhPlug / ghPlug_m (w n y t r) in M using J :=
  ⟪Initial(n,y,r) ∧ ∀ i∈w,∀ j∈w,Formula.satisfies_isOrdinalAddition_iff(j,n,i) →
    ∀ a∈w,rd_entry0_sat_l(i,a,t)↔rd_entry0_sat_l(j,a,r)⟫

theorem natural_right_remainder {w n j : M.Domain} (hw:M.IsOmega w)
    (nw:M.mem n w) (jw:M.mem j w) (notlt:¬M.mem j n) :
    ∃ i,M.mem i w∧M.IsOrdinalAddition J j n i := by
  have ord := hw.members_areOrdinals K
  rcases KP.ordinal_trichotomy_l K (ord n nw) (ord j jw) with eq|nj|jn
  · obtain ⟨z,ze,zw⟩ := hw.1.1
    exact ⟨z,zw,(ZF.ordinalAddition_zero_iff Z J ze).mpr eq.symm⟩
  · obtain ⟨i,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J (ord n nw) (ord j jw) nj
    have iw := (ZF.ordinalAddition_right_eq_or_mem Z J (ord n nw) add.right_isOrdinal add).elim
      (fun eq=>eq.symm ▸ jw) (fun ij=>(hw.isOrdinal K).transitive j jw i ij)
    exact ⟨i,iw,add⟩
  · exact (notlt jn).elim

theorem plug_exists {w R n y t : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w) (yr : M.mem y R) (tr : M.mem t R) :
    ∃ r,M.mem r R ∧ GhPlug Z w n y t r := by
  have ord := real.1.members_areOrdinals K
  have disj {i j : M.Domain} (iw:M.mem i w) (jw:M.mem j w) (add:M.IsOrdinalAddition J j n i) : ¬M.mem j n := by
    intro jn
    rcases ZF.ordinalAddition_left_eq_or_mem Z J (ord i iw) add with eq|nj
    · exact KP.mem_irrefl_d K n (eq.symm ▸ jn)
    · exact KP.mem_irrefl_d K j ((ord j jw).transitive n nj j jn)
  obtainₛ (point) r,rf,read := ⟪j∈w ↦ a∈w | (j∈n ∧ rd_entry0_sat_l(j,a,y)) ∨
    ∃ i∈w,Formula.satisfies_isOrdinalAddition_iff(j,n,i) ∧ rd_entry0_sat_l(i,a,t)⟫ using J
  case value =>
    intro j jw
    by_cases jn : M.mem j n
    · obtain ⟨a,aw,ja⟩ := ((real.2 y).mp yr).2.2 j jw
      exact ⟨a,aw,.inl ⟨jn,ja⟩,fun b h=>h.elim (fun h=>((real.2 y).mp yr).1.2 j a b ja h.2)
        (fun ⟨i,iw,add,_⟩=>(disj iw jw add jn).elim)⟩
    · obtain ⟨i,iw,add⟩ := natural_right_remainder Z real.1 nw jw jn
      obtain ⟨a,aw,ia⟩ := ((real.2 t).mp tr).2.2 i iw
      refine ⟨a,aw,.inr ⟨i,iw,add,ia⟩,?_⟩
      rintro b (h|⟨k,kw,add',kb⟩)
      · exact (jn h.1).elim
      · obtain rfl := ZF.ordinalAddition_right_injective Z J (ord n nw) (ord i iw) (ord k kw) add add'
        exact ((real.2 t).mp tr).1.2 i a b ia kb
  refine ⟨r,(real.2 r).mpr rf,?_ ,?_⟩
  · intro j jn a ja
    exact (read j a).mpr ⟨(real.1.isOrdinal K).transitive n nw j jn,.inl ⟨jn,ja⟩⟩
  · intro i iw j jw add a aw
    refine ⟨fun ia=>(read j a).mpr ⟨jw,.inr ⟨i,iw,add,ia⟩⟩,?_⟩
    intro ja
    rcases ((read j a).mp ja).2 with h|⟨k,kw,add',ka⟩
    · exact (disj iw jw add h.1).elim
    · obtain rfl := ZF.ordinalAddition_right_injective Z J (ord n nw) (ord i iw) (ord k kw) add add'
      exact ka

theorem plug_unique {w R n y t r r' : M.Domain} (real:Baire_d J w R)
    (nw:M.mem n w) (yr:M.mem y R) (tr:M.mem t R)
    (rr:M.mem r R) (rr':M.mem r' R) (a:GhPlug Z w n y t r) (b:GhPlug Z w n y t r') :
    r=r' := by
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 r).mp rr)) (fn0_of_function_l K ((real.2 r').mp rr'))
  intro j jw
  by_cases jn:M.mem j n
  · obtain ⟨v,_,jv⟩ := ((real.2 y).mp yr).2.2 j jw
    exact ⟨v,a.1 j jn v jv,b.1 j jn v jv⟩
  · obtain ⟨i,iw,add⟩ := natural_right_remainder Z real.1 nw jw jn
    obtain ⟨v,vw,iv⟩ := ((real.2 t).mp tr).2.2 i iw
    exact ⟨v,(a.2 i iw j jw add v vw).mp iv,(b.2 i iw j jw add v vw).mp iv⟩

/-- Compatibility of adjacent prefixes: a single prepended digit is
exactly the old tail at the shorter prefix. -/
theorem plug_previous {w R n m y a t c r z : M.Domain} (real:Baire_d J w R)
    (nw:M.mem n w) (_mw:M.mem m w) (nm:M.SuccessorOf m n)
    (ze:∀ v,¬M.mem v z) (_zw:M.mem z w)
    (_yr:M.mem y R) (_tr:M.mem t R) (cr:M.mem c R) (rr:M.mem r R)
    (ya:Rd_entry_d n a y) (ca:Rd_entry_d z a c) (ct:Shift (M:=M) w c t)
    (plug:GhPlug Z w m y t r) :
    GhPlug Z w n y c r := by
  have ord := real.1.members_areOrdinals K
  refine ⟨fun i in' v iv=>plug.1 i ((nm i).mpr (.inl in')) v iv,?_⟩
  intro i iw j jw add v vw
  by_cases ez:i=z
  · subst i
    have jn := (ZF.ordinalAddition_zero_iff Z J ze).mp add
    subst j
    have ra := plug.1 n nm.predecessor_mem a ya
    exact ⟨fun cv=>(((real.2 c).mp cr).1.2 z a v ca cv) ▸ ra,
      fun rv=>(((real.2 r).mp rr).1.2 n a v ra rv) ▸ ca⟩
  · have nonempty : ∃ k,M.mem k i := Classical.byContradiction fun no=>
      ez (Z.1.eq_of_same_members i z fun k=>iff_of_false (fun h=>no ⟨k,h⟩) (ze k))
    obtain ⟨p,pw,pi⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z iw nonempty
    obtain ⟨u,nu,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ord p pw)
    obtain ⟨u',mu,_⟩ := ZF.ordinalAddition_existsUnique Z J m (ord p pw)
    have mu' := Structure.natural_add_left_successor Z J real.1 nw nm pw nu mu
    obtain ⟨v',nv',vj⟩ := (ZF.ordinalAddition_successor_iff Z J (ord p pw) pi).mp add
    have eq : v'=u := by
      obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z J n (ord p pw)
      exact (uniq v' nv').trans (uniq u nu).symm
    have uj : u'=j := mu'.eq Z.1 (eq ▸ vj)
    subst u'
    exact (ct p pw i iw pi v vw).symm.trans (plug.2 p pw j jw mu v vw)

#print axioms plug_exists
#print axioms plug_unique
#print axioms plug_previous
end UltimateL.RouteUniform
