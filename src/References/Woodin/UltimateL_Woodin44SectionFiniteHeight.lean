import UltimateL_Woodin44SectionRankSlices
import YesMetaZFC.SetTheory.Ord.NaturalPrime

/-! Quantitative finite-cylinder bound: the budget is an actual
internal natural d with n+d=m, where m is the last allowed level.
The proof uses internal Foundation on bad ranks and native ordinal
addition. It is not an induction on an external Nat. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem section_finite_remainder {w n m : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (mw : M.mem m w)
    (nm : n=m ∨ M.mem n m) :
    ∃ d, M.mem d w ∧ M.IsOrdinalAddition J m n d := by
  have no := (hw.isOrdinal K).mem nw
  have mo := (hw.isOrdinal K).mem mw
  rcases nm with rfl|nm
  · obtain ⟨z,zero,zw⟩ := hw.1.1
    exact ⟨z,zw,(ZF.ordinalAddition_zero_iff Z J zero).mpr rfl⟩
  · obtain ⟨d,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J no mo nm
    have do' := add.right_isOrdinal
    exact ⟨d,(ZF.ordinalAddition_right_eq_or_mem Z J no do' add).elim
      (fun eq => eq.symm ▸ mw) (fun lt => (hw.isOrdinal K).transitive m mw d lt),add⟩

include Z in
/-- Advancing one actual natural level spends exactly one unit of
the internal natural remainder. -/
theorem section_finite_remainder_step {w n k m d e : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (dw : M.mem d w) (ew : M.mem e w)
    (succ : M.SuccessorOf k n)
    (add : M.IsOrdinalAddition J m n d) (add' : M.IsOrdinalAddition J m k e) :
    M.SuccessorOf d e := by
  have eo := (hw.isOrdinal K).mem ew
  obtain ⟨p,pa,_⟩ := ZF.ordinalAddition_existsUnique Z J n eo
  have ms := Structure.natural_add_left_successor Z J hw nw succ ew pa add'
  obtainₛ d',ds := ⟪succₛ(e)⟫
  have val : M.IsOrdinalAddition J m n d' :=
    (ZF.ordinalAddition_successor_iff Z J eo ds).mpr ⟨p,pa,ms⟩
  have eq := ZF.ordinalAddition_right_injective Z J ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem dw)
    (KP.successor_isOrdinal K eo ds) add val
  exact eq.symm ▸ ds

include Z in
theorem finite_section_rank_upper {w Q C S G m a n d α : M.Domain}
    (hw : M.IsOmega w) (edge : Edge_d J w C S) (wr : Wr_d J C S G)
    (mw : M.mem m w)
    (cut : ∀ b, M.mem b C → ∃ k, M.mem k w ∧ Fn0_d k Q b ∧ (k=m ∨ M.mem k m))
    (nw : M.mem n w) (word : Fn0_d n Q a) (dw : M.mem d w)
    (add : M.IsOrdinalAddition J m n d) (aα : Rd_entry_d a α G) :
    α=d ∨ M.mem α d := by
  rcases KP.ordinal_trichotomy_l K (wr.2.2 a α aα).1 ((hw.isOrdinal K).mem dw) with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · exfalso
    obtainₛ U,un := ⟪α ∪ {α}⟫
    obtainₛ Bad,read := ⟪i ∈ U | ∃ b ∈ C, ∃ k ∈ w, ∃ e ∈ w,
      rd_entry0_sat_l(b,i,G) ∧ Fn0_d(k,Q,b) ∧ Formula.satisfies_isOrdinalAddition_iff(m,k,e) ∧ e ∈ i⟫ using J
    obtain ⟨i,iBad,least⟩ := KP.mem_minimal_exists_d K ⟨α,(read α).mpr
      ⟨(un α).mpr (.inr rfl),a,(wr.2.1 a).mpr ⟨α,aα⟩,n,nw,d,dw,aα,word,add,gt⟩⟩
    obtain ⟨iU,b,bC,k,kw,e,ew,bi,bf,kadd,ei⟩ := (read i).mp iBad
    obtain ⟨c,j,cC,cb,cj,ej⟩ := ((wr.2.2 b i bi).2 e).mp ei
    obtain ⟨l,lw,cf,lm⟩ := cut c cC
    have st := ((edge.2 b c).mp cb).2.2
    have sk := (tree_step_iff_l J Z hw kw lw (fn0_function_l K bf) (fn0_function_l K cf)).mp st
    obtain ⟨f,fw,fa⟩ := section_finite_remainder Z hw lw mw lm
    have ef := section_finite_remainder_step Z hw kw ew fw sk.1 kadd fa
    have fj : M.mem f j := ej.elim (fun eq => eq ▸ ef.predecessor_mem)
      (fun lt => (wr.2.2 c j cj).1.transitive e lt f ef.predecessor_mem)
    have ji := ((wr.2.2 b i bi).2 j).mpr ⟨c,j,cC,cb,cj,.inl rfl⟩
    have jU : M.mem j U := (un j).mpr (.inl (((un i).mp iU).elim
      (fun lt => (wr.2.2 a α aα).1.transitive i lt j ji) (fun eq => eq ▸ ji)))
    exact least j ((read j).mpr ⟨jU,c,cC,l,lw,f,fw,cj,cf,fa,fj⟩) ji

include Z in
/-- A single actual branch whose prefixes through m all lie in the
negative section attains at least the full finite remainder at its
prefix of length n. The branch need not be a branch of the entire
negative section; it may disagree immediately after m. -/
theorem finite_section_rank_lower {w Q C S G m a n d α b : M.Domain}
    (hw : M.IsOmega w) (edge : Edge_d J w C S) (wr : Wr_d J C S G)
    (mw : M.mem m w) (bf : M.IsSetFunctionFromTo J b w Q)
    (through : ∀ t k, M.mem k w → (k=m ∨ M.mem k m) → Fn0_d k Q t → M.MemberSubset t b → M.mem t C)
    (nw : M.mem n w) (nm : n=m ∨ M.mem n m)
    (word : Fn0_d n Q a) (sub : M.MemberSubset a b) (dw : M.mem d w)
    (add : M.IsOrdinalAddition J m n d) (aα : Rd_entry_d a α G) :
    d=α ∨ M.mem d α := by
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem dw) (wr.2.2 a α aα).1 with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · exfalso
    obtainₛ U,un := ⟪α ∪ {α}⟫
    obtainₛ Bad,read := ⟪i ∈ U | ∃ t ∈ C, ∃ k ∈ w, ∃ e ∈ w,
      rd_entry0_sat_l(t,i,G) ∧ Fn0_d(k,Q,t) ∧ t ⊆ b ∧
      ((∀ z,z ∈ k ↔ z ∈ m) ∨ k ∈ m) ∧ Formula.satisfies_isOrdinalAddition_iff(m,k,e) ∧ i ∈ e⟫ using J
    have leRead (k : M.Domain) : (k=m ∨ M.mem k m) ↔ ((∀ z,M.mem z k ↔ M.mem z m) ∨ M.mem k m) :=
      ⟨fun h => h.imp (fun (eq : k=m) => by subst k; exact fun _ => Iff.rfl) id,
        fun h => h.imp (Z.1.eq_of_same_members k m) id⟩
    obtain ⟨i,iBad,least⟩ := KP.mem_minimal_exists_d K ⟨α,(read α).mpr
      ⟨(un α).mpr (.inr rfl),a,(wr.2.1 a).mpr ⟨α,aα⟩,n,nw,d,dw,aα,word,sub,(leRead n).mp nm,add,gt⟩⟩
    obtain ⟨iU,t,tC,k,kw,e,ew,ti,tf,tb,km,ka,ie⟩ := (read i).mp iBad
    have klt : M.mem k m := by
      rcases (leRead k).mpr km with rfl|lt
      · obtain ⟨z,zero,zw⟩ := hw.1.1
        have ze := ZF.ordinalAddition_right_injective Z J ((hw.isOrdinal K).mem mw)
          ((hw.isOrdinal K).mem zw) ((hw.isOrdinal K).mem ew)
          ((ZF.ordinalAddition_zero_iff Z J zero).mpr rfl) ka
        exact (zero i (ze.symm ▸ ie)).elim
      · exact lt
    obtain ⟨l,ls,lw⟩ := hw.1.2 k kw
    have lm : l=m ∨ M.mem l m := by
      rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem lw) ((hw.isOrdinal K).mem mw) with eq|lt|gt'
      · exact .inl eq
      · exact .inr lt
      · rcases (ls m).mp gt' with mk|eq
        · exact (KP.mem_irrefl_d K m (((hw.isOrdinal K).mem mw).transitive k klt m mk)).elim
        · exact (KP.mem_irrefl_d K m ((Z.1.eq_of_same_members m k eq).symm ▸ klt)).elim
    obtain ⟨c,cf,cr,_⟩ := ds_prefix_l J Z hw bf lw
    have cb := (ds_restrict_iff_l J cf bf.1).mp cr
    have tc := ds_prefix_mono_l J (fn0_function_l K tf) cf.1
      ((ds_restrict_iff_l J (fn0_function_l K tf) bf.1).mpr tb) cr
      (fun v vv => (ls v).mpr (.inl vv))
    have cC := through c l lw lm (fn0_of_function_l K cf) cb
    have st := (tree_step_iff_l J Z hw kw lw (fn0_function_l K tf) cf).mpr ⟨ls,tc⟩
    have ct := (edge.2 t c).mpr ⟨tC,cC,st⟩
    obtain ⟨j,cj⟩ := (wr.2.1 c).mp cC
    have ji := ((wr.2.2 t i ti).2 j).mpr ⟨c,j,cC,ct,cj,.inl rfl⟩
    obtain ⟨f,fw,fa⟩ := section_finite_remainder Z hw lw mw lm
    have ef := section_finite_remainder_step Z hw kw ew fw ls ka fa
    have jf : M.mem j f := by
      rcases (ef i).mp ie with iff'|eq
      · exact ((hw.isOrdinal K).mem fw).transitive i iff' j ji
      · exact (Z.1.eq_of_same_members i f eq) ▸ ji
    have jU : M.mem j U := (un j).mpr (.inl (((un i).mp iU).elim
      (fun lt => (wr.2.2 a α aα).1.transitive i lt j ji) (fun eq => eq ▸ ji)))
    exact least j ((read j).mpr ⟨jU,c,cC,l,lw,f,fw,cj,fn0_of_function_l K cf,cb,(leRead l).mp lm,fa,jf⟩) ji

#print axioms finite_section_rank_lower
#print axioms section_finite_remainder
#print axioms section_finite_remainder_step
#print axioms finite_section_rank_upper
end UltimateL.Intro.RankMarker
