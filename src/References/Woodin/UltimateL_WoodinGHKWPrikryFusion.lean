import UltimateL_WoodinGHKWPrikryDecide

/-! Uniform simultaneous direct decisions for a system of regular
truth sets indexed by any internally countable ground set. The
result uses no external enumeration of the indices and the canonical
upper does not depend on an injection into omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

set_predicate GhKWMeetAll / ghKWMeetAll_m (D I f Y) in M using Z.1 :=
  ⟪∀ d, d∈Y ↔ d∈D ∧ ∀ i∈I, ∀ B, rd_entry0_sat_l(i,B,f) → d∈B⟫

include Z in
theorem gh_kw_small_meet {w D U I f : M.Domain} (u : Maximal_d (ℳ:=M) D U)
    (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w) (ff : Fn0_d I U f) :
    ∃ Y, GhKWMeetAll D I f Y ∧ M.mem Y U := by
  obtain ⟨j,ji⟩ := small
  obtainₛ (point) b,bf,bb := ⟪n∈w ↦ B∈U | ∀ d, d∈B ↔ d∈D ∧
    ∀ i∈I, rd_entry0_sat_l(i,n,j) → ∀ A, rd_entry0_sat_l(i,A,f) → d∈A⟫ using J
  case value =>
    intro n _
    by_cases hit : ∃ i, M.mem i I ∧ Rd_entry_d i n j
    · obtain ⟨i,ii,in'⟩ := hit
      obtain ⟨B,bu,ib⟩ := ff.2.1 i ii
      have law d : M.mem d B ↔ M.mem d D ∧ ∀ l, M.mem l I → Rd_entry_d l n j →
          ∀ A, Rd_entry_d l A f → M.mem d A := by
        refine ⟨fun db => ⟨u.1.1 B bu d db,?_⟩,fun h => h.2 i ii in' B ib⟩
        intro l _ ln A la
        obtain rfl := ji.2 l i n ln in'
        exact (fn0_function_l K ff).1.2 _ _ _ ib la ▸ db
      exact ⟨B,bu,law,fun W h => Z.1.eq_of_same_members B W fun d => (law d).trans (h d).symm⟩
    · have law d : M.mem d D ↔ M.mem d D ∧ ∀ l, M.mem l I → Rd_entry_d l n j →
          ∀ A, Rd_entry_d l A f → M.mem d A :=
        ⟨fun m => ⟨m,fun l ll ln => (hit ⟨l,ll,ln⟩).elim⟩,And.left⟩
      exact ⟨D,u.1.2.1,law,fun W h => Z.1.eq_of_same_members D W fun d => (law d).trans (h d).symm⟩
  obtain ⟨V,vu,inside⟩ := gh_countable_meet Z u cc (fn0_of_function_l K bf)
  obtainₛ Y,y := ⟪d∈D | ∀ i∈I, ∀ B, rd_entry0_sat_l(i,B,f) → d∈B⟫
  refine ⟨Y,y,u.1.2.2.1 V Y vu ?_ (fun d dy => ((y d).mp dy).1)⟩
  intro d dv
  refine (y d).mpr ⟨u.1.1 V vu d dv,fun i ii B ib => ?_⟩
  obtain ⟨n,nw,in'⟩ := ji.1.2.2 i ii
  obtain ⟨A,_,na⟩ := bf.2.2 n nw
  exact ((((bb n A).mp na).2 d).mp (inside d dv n A na)).2 i ii in' B ib

set_predicate GhKWMeetColumn / ghKWMeetColumn_m (D I H q A) in M using Z.1 :=
  ⟪∀ d, d∈A ↔ d∈D ∧ ∀ i∈I, ∀ G, rd_entry0_sat_l(i,G,H) →
    ∀ B, rd_entry0_sat_l(q,B,G) → d∈B⟫

include Z in
theorem gh_kw_upper_meet {w D U I S E H : M.Domain} (u : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (small : M.CardinalLessOrEqual J I w) (upper : M.IsFunctionSpace J E S U) (hf : Fn0_d I E H) :
    ∃ L, Fn0_d S U L ∧ (∀ q A, Rd_entry_d q A L ↔ M.mem q S ∧ GhKWMeetColumn D I H q A) ∧
      ∀ i G, Rd_entry_d i G H → GhKWThins S L G := by
  obtainₛ (point) L,lf,lr := ⟪q∈S ↦ A∈U | GhKWMeetColumn(D,I,H,q,A)⟫ using J
  case value =>
    intro q qs
    obtainₛ (point) col,colf,colr := ⟪i∈I ↦ B∈U |
      ∃ G, rd_entry0_sat_l(i,G,H) ∧ rd_entry0_sat_l(q,B,G)⟫ using J
    case value =>
      intro i ii
      obtain ⟨G,ge,ig⟩ := hf.2.1 i ii
      have gf := (upper G).mp ge
      obtain ⟨B,bu,qb⟩ := gf.2.2 q qs
      refine ⟨B,bu,⟨G,ig,qb⟩,?_⟩
      rintro W ⟨G',ig',qw⟩
      obtain rfl := (fn0_function_l K hf).1.2 i G G' ig ig'
      exact gf.1.2 q B W qb qw
    obtain ⟨A,read,au⟩ := gh_kw_small_meet Z u cc small (fn0_of_function_l K colf)
    have law : GhKWMeetColumn D I H q A := fun d => (read d).trans (and_congr_right fun _ => ⟨
      fun h i ii G ig B qb => h i ii B ((colr i B).mpr ⟨ii,G,ig,qb⟩),
      fun h i ii B ib => by
        obtain ⟨_,G,ig,qb⟩ := (colr i B).mp ib
        exact h i ii G ig B qb⟩)
    exact ⟨A,au,law,fun A' law' => Z.1.eq_of_same_members A A' fun d => (law d).trans (law' d).symm⟩
  refine ⟨L,fn0_of_function_l K lf,lr,?_⟩
  intro i G ig q _ A B qa qb d da
  exact ((((lr q A).mp qa).2 d).mp da).2 i (hf.bound_l ig).1 G ig B qb

set_predicate GhKWChoiceTable / ghKWChoiceTable_m (w D U S E I Jx F H) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(H) ∧ ∀ i G, rd_entry0_sat_l(i,G,H) ↔
    i∈I ∧ ∃ C, rd_entry0_sat_l(i,C,Jx) ∧ GhKWPureChoice(w,D,U,S,E,C,F,G)⟫

set_predicate GhKWFused / ghKWFused_m (w D U S E I Jx F G) in M using Z, Z.1, J :=
  ⟪∃ H L, GhKWChoiceTable(w,D,U,S,E,I,Jx,F,H) ∧ Formula.satisfies_isRelation_iff(L) ∧
    (∀ q C, rd_entry0_sat_l(q,C,L) ↔ q∈S ∧ GhKWMeetColumn(D,I,H,q,C)) ∧
    Formula.satisfies_isRelation_iff(G) ∧ ∀ q C, rd_entry0_sat_l(q,C,G) ↔ q∈S ∧ GhKWMeetRow(F,L,q,C)⟫

theorem gh_kw_fused_unique {w D U S E I Jx F G G' : M.Domain}
    (c : GhKWFused Z w D U S E I Jx F G) (c' : GhKWFused Z w D U S E I Jx F G') : G=G' := by
  obtain ⟨H,L,h,rl,lr,rg,gr⟩ := c
  obtain ⟨H',L',h',rl',lr',rg',gr'⟩ := c'
  obtain rfl : H=H' := h.1.eq_of_pairMember_iff Z.1 h'.1 (fun i B => (h.2 i B).trans (h'.2 i B).symm)
  obtain rfl : L=L' := rl.eq_of_pairMember_iff Z.1 rl' (fun i B => (lr i B).trans (lr' i B).symm)
  exact rg.eq_of_pairMember_iff Z.1 rg' (fun i B => (gr i B).trans (gr' i B).symm)

theorem gh_kw_simultaneous {w D U S E P O I Jx B0 s F p : M.Domain}
    (f : GhKWFrame Z w D U S E P O) (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w)
    (fam : Fn0_d I B0 Jx) (regular : ∀ i C, Rd_entry_d i C Jx → Regular_d M P O P (fun q => M.mem q C))
    (ss : M.mem s S) (ff : Fn0_d S U F) (pair : KPair_d M p s F) :
    ∃ G r, GhKWFused Z w D U S E I Jx F G ∧ Fn0_d S U G ∧ KPair_d M r s G ∧ Below_d M P O P r p ∧
      ∀ i C, Rd_entry_d i C Jx → (M.mem r C ∨ Neg_d M P O P (fun q => M.mem q C) r) := by
  obtainₛ (point) H,hf,hr := ⟪i∈I ↦ G∈E | ∃ C, rd_entry0_sat_l(i,C,Jx) ∧ GhKWPureChoice(w,D,U,S,E,C,F,G)⟫ using J
  case value =>
    intro i ii
    obtain ⟨C,_,ic⟩ := fam.2.1 i ii
    obtain ⟨G,_,g,gf,_,_,_⟩ := gh_kw_decide_regular Z f (regular i C ic) ss ff pair
    refine ⟨G,(f.upper G).mpr (fn0_function_l K gf),⟨C,ic,g⟩,?_⟩
    rintro T ⟨C',ic',g'⟩
    obtain rfl := (fn0_function_l K fam).1.2 i C C' ic ic'
    exact gh_kw_pure_choice_unique Z g g'
  obtain ⟨L,lf,lr,lows⟩ := gh_kw_upper_meet Z f.filter cc small f.upper (fn0_of_function_l K hf)
  obtain ⟨G,gf,downF,downL,gr⟩ := gh_kw_row_meet Z f.filter.1 ff lf
  obtain ⟨r,rp⟩ := J.total s G
  have rr := gh_kw_pair_member Z f ss gf rp
  have pp := gh_kw_pair_member Z f ss ff pair
  refine ⟨G,r,⟨H,L,⟨hf.1.1,hr⟩,(fn0_function_l K lf).1.1,lr,(fn0_function_l K gf).1.1,gr⟩,gf,rp,
    gh_kw_below_pair Z f pair rp pp rr (gh_kw_permits_refl Z _ _ _) downF,?_⟩
  intro i C ic
  obtain ⟨T,b,unique',tf,st,_,yes⟩ := gh_kw_decide_regular Z f (regular i C ic) ss ff pair
  have it := (hr i T).mpr ⟨(fam.bound_l ic).1,C,ic,unique'⟩
  have br := gh_kw_pair_member Z f ss tf st
  have below := gh_kw_below_pair Z f st rp br rr (gh_kw_permits_refl Z _ _ _)
    (gh_kw_thins_trans lf downL (lows i T it))
  exact yes.imp ((regular i C ic).1 b r br below) (fun n q qr => n q (below_trans_l f.preorder br qr below))

#print axioms gh_kw_upper_meet
#print axioms gh_kw_fused_unique
#print axioms gh_kw_simultaneous
end UltimateL.Intro.RankMarker
