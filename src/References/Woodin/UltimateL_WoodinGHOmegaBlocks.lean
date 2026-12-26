import UltimateL_WoodinGHBinaryClub
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Ideal.ClubFilterIntersection

/-! # Building a correct assignment in ZF

First replace each rank by an increasing limit ordinal L. Assign
L + ω and collect all ladders n ↦ L + n by replacement. This
works for an arbitrary relation admitting a strict rank into κ. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ A R X r : M.Domain} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal J κ)

include hw wk reg in
theorem gh_limit_spacing : ∃ f, Fn0_d κ κ f ∧ M.IsIncreasingOrdinalSequence J f κ ∧
    ∀ i x, Rd_entry_d i x f → M.IsLimitOrdinal x := by
  have ord := reg.isCardinal.1
  obtainₛ L,h := ⟪x ∈ κ | Oc_acc_d(κ,x)⟫
  have club : Oc_club_d κ L := by
    refine ⟨⟨fun x hx => ((h x).mp hx).1,?_⟩,?_⟩
    · intro x xk acc
      exact (h x).mpr ⟨xk,acc.1.imp fun _ b => ⟨b.1,((h _).mp b.2).1⟩,
        fun y hy => (acc.2 y hy).imp fun _ b => ⟨b.1,b.2.1,((h _).mp b.2.2).1⟩⟩
    · intro x xk
      obtain ⟨y,_,lim,xy,yk,_⟩ := ZF.oa_omega_bound_l Z J hw reg.isLimitOrdinal reg wk xk
      exact ⟨y,(h y).mpr ⟨yk,⟨x,xy,xk⟩,fun v vy => (lim.2.2 v vy).imp
        fun u b => ⟨b.1,b.2,ord.transitive y yk u b.1⟩⟩,xy⟩
  obtain ⟨f,ff,inc⟩ := oc_club_increasing_l Z reg club
  refine ⟨f,fn0_of_function_l K (ff.mono_target_l J club.1.1),inc,?_⟩
  intro i x ix
  obtain ⟨xk,acc⟩ := (h x).mp (ff.output_mem_of_pairMember ix)
  exact acc.limit_l (ord.mem xk)

include hw reg in
theorem gh_omega_ladders {L S : M.Domain} (lf : Fn0_d A κ L) (sw : Rq_words_d ω κ S) :
    ∃ B, Fn0_d A S B ∧ ∀ i l b, Rd_entry_d i l L → Rd_entry_d i b B →
      ∀ n y, Rd_entry_d n y b ↔ M.mem n ω ∧ M.IsOrdinalAddition J y l n := by
  have one l (lk : M.mem l κ) : ∃ b, M.mem b S ∧
      ∀ n y, Rd_entry_d n y b ↔ M.mem n ω ∧ M.IsOrdinalAddition J y l n := by
    obtainₛ (point) b,bf,law := ⟪n ∈ ω ↦ y ∈ κ | ordAdd(y,l,n)⟫ using J
    case value =>
      intro n nw
      obtain ⟨y,add,uniq⟩ := ZF.ordinalAddition_existsUnique Z J l ((hw.isOrdinal K).mem nw)
      exact ⟨y,ZF.oa_finite_bound_l Z J hw reg.isLimitOrdinal lk nw add,add,fun _ h => (uniq _ h).symm⟩
    exact ⟨b,(sw b).mpr (fn0_of_function_l K bf),law⟩
  obtainₛ (point) B,bf,read := ⟪i ∈ A ↦ b ∈ S | ∃ l, rd_entry0_sat_l(i,l,L) ∧ b ∈ S ∧
    ∀ n y, rd_entry0_sat_l(n,y,b) ↔ n ∈ ω ∧ ordAdd(y,l,n)⟫ using J
  case value =>
    intro i hi
    obtain ⟨l,lk,il⟩ := lf.2.1 i hi
    obtain ⟨b,bs,law⟩ := one l lk
    refine ⟨b,bs,⟨l,il,bs,law⟩,?_⟩
    rintro c ⟨m,im,cs,law'⟩
    obtain rfl := (fn0_function_l K lf).1.2 _ _ _ il im
    apply ((sw b).mp bs).ext_l Z.1 ((sw c).mp cs)
    intro n nw
    obtain ⟨y,_,ny⟩ := ((sw b).mp bs).2.1 n nw
    exact ⟨y,ny,(law' n y).mpr ((law n y).mp ny)⟩
  refine ⟨B,fn0_of_function_l K bf,?_⟩
  intro i l b il ib
  obtain ⟨_,m,im,_,law⟩ := (read i b).mp ib
  obtain rfl := (fn0_function_l K lf).1.2 _ _ _ il im
  exact law

set_option maxHeartbeats 650000 in
include hw wk reg in
theorem gh_correct_of_rank (rf : Fn0_d A κ r)
    (rank : ∀ i j x y, Rd_entry_d i x r → Rd_entry_d j y r → Rd_entry_d i j R → M.mem x y) :
    ∃ a, GhCorrect (M := M) ω κ A R a := by
  have ord := reg.isCardinal.1
  have ow := hw.isOrdinal K
  obtain ⟨f,ff,inc,lim⟩ := gh_limit_spacing Z hw wk reg
  obtain ⟨L,comp⟩ := cp0_exists_l K rf ff
  have lf := comp.1
  obtainₛ (point) a,af,read := ⟪i ∈ A ↦ x ∈ κ | ∃ l, rd_entry0_sat_l(i,l,L) ∧ ordAdd(x,l,ω)⟫ using J
  case value =>
    intro i hi
    obtain ⟨l,lk,il⟩ := lf.2.1 i hi
    obtain ⟨x,add,_,_,xk,_⟩ := ZF.oa_omega_bound_l Z J hw reg.isLimitOrdinal reg wk lk
    refine ⟨x,xk,⟨l,il,add⟩,?_⟩
    rintro y ⟨m,im,add'⟩
    obtain rfl := (fn0_function_l K lf).1.2 _ _ _ il im
    obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique Z J l ow
    exact (un x add).trans (un y add').symm
  obtain ⟨S,space⟩ := ZF.exists_functionSpace Z J ω κ
  have sw := (rq_words_l Z).mpr space
  obtain ⟨B,bf,ladders⟩ := gh_omega_ladders Z hw reg lf sw
  refine ⟨a,fn0_of_function_l K af,?_,S,B,sw,bf,?_⟩
  · intro i x ix
    obtain ⟨_,l,il,add⟩ := (read i x).mp ix
    obtain ⟨u,iu,ul⟩ := (comp.entry_l rf ff).mp il
    obtain ⟨x',add',xl,lx,_,_⟩ := ZF.oa_omega_bound_l Z J hw reg.isLimitOrdinal reg wk (lf.bound_l il).2
    obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique Z J l ow
    obtain rfl := (un x add).trans (un x' add').symm
    obtain ⟨z,zx,lz⟩ := xl.2.2 l lx
    refine ⟨z,zx,?_⟩
    intro j y jy ji
    obtain ⟨_,m,jm,ya⟩ := (read j y).mp jy
    obtain ⟨v,jv,vm⟩ := (comp.entry_l rf ff).mp jm
    have ml := inc.2 v (rf.bound_l jv).2 u (rf.bound_l iu).2 (rank j i v u jv iu ji) m l vm ul
    obtain ⟨y',ya',_,_,_,least⟩ := ZF.oa_omega_bound_l Z J hw reg.isLimitOrdinal reg wk (lf.bound_l jm).2
    obtain ⟨_,_,uy⟩ := ZF.ordinalAddition_existsUnique Z J m ow
    obtain rfl := (uy y ya).trans (uy y' ya').symm
    exact ordinal_down_l K (ord.mem (af.output_mem_of_pairMember jy)) (xl.1.mem zx) (least l (lim u l ul) ml) lz
  · intro i x b ix ib
    obtain ⟨_,l,il,add⟩ := (read i x).mp ix
    have law := ladders i l b il ib
    refine ⟨?_,?_,?_⟩
    · intro n y ny
      exact (ZF.ordinalAddition_mem_iff Z J ow add).mpr (.inr ⟨n,(law n y).mp ny⟩)
    · intro n m y z nm ny mz
      obtain ⟨nw,yn⟩ := (law n y).mp ny
      obtain ⟨mw,zm⟩ := (law m z).mp mz
      exact ZF.ordinalAddition_isIncreasingOnOrdinals Z J (ord.mem (lf.bound_l il).2)
        n m (ow.mem nw) (ow.mem mw) nm y z yn zm
    · intro t tx
      obtain ⟨V,values,un⟩ := (ZF.ordinalAddition_limit_iff Z J (hw.isLimitOrdinal K)).mp add
      obtain ⟨y,yv,ty⟩ := (un t).mp tx
      obtain ⟨n,nw,yn⟩ := (values y).mp yv
      exact ⟨n,y,(law n y).mpr ⟨nw,yn⟩,ty⟩


variable {θ : M.Domain} (tk : M.mem θ κ) (small : M.CardinalLessOrEqual J A θ)
    (order : M.IsSetCodedWellOrder J R A) (space : GhCorrectSpace (M := M) ω κ A R X)

include reg tk small order in
theorem gh_small_order_rank : ∃ r, Fn0_d A κ r ∧
    ∀ i j x y, Rd_entry_d i x r → Rd_entry_d j y r → Rd_entry_d i j R → M.mem x y := by
  obtain ⟨β,type,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have bo := type.isOrdinal Z J order
  have sub : M.MemberSubset β κ := by
    rcases KP.ordinal_trichotomy_l K bo reg.isCardinal.1 with eq | bk | kb
    · exact eq ▸ (fun _ h => h)
    · exact reg.isCardinal.1.transitive β bk
    · obtain ⟨v,vf⟩ := (type.equinumerous Z J order).symm Z J
      obtain ⟨u,uf⟩ := small
      obtainₛ t,tf := ⟪κ ↪ β⟫ using J via (bo.transitive κ kb)
      obtain ⟨s,sf⟩ := ZF.exists_compositionInjection Z J tf vf.1
      exact (ZF.cardinal_not_le_member_l J Z reg.isCardinal tk (ZF.exists_compositionInjection Z J sf uf)).elim
  obtain ⟨f,collapse,ran⟩ := type
  have ff : M.IsSetFunctionFromTo J f A β :=
    ⟨collapse.1,collapse.2.1,fun i hi => ((collapse.2.1 i).mp hi).imp
      fun x ix => ⟨(ran x).mpr ⟨i,ix⟩,ix⟩⟩
  exact ⟨f,fn0_of_function_l K (ff.mono_target_l J sub),
    fun _ _ _ _ ix jy => (collapse.relation_iff_mem Z J order ix jy).mp⟩

include reg tk small in
theorem gh_small_assignment_bound {a : M.Domain} (af : Fn0_d A κ a) :
    ∃ z, M.mem z κ ∧ GhInside a z := by
  obtain ⟨δ,e,dk,_,bij⟩ := ZF.small_enumeration_l J Z reg.isCardinal tk small
  obtainₛ g,gf,read := ⟪a ∘ e⟫ via bij.1.1, (fn0_function_l K af)
  obtainₛ V,ran := ⟪ranₛ(g)⟫ via gf
  obtain ⟨β,bk,bound⟩ := (reg.range_bounded_of_domain_mem Z J dk gf ran).exists_bound
  obtain ⟨z,zk,bz⟩ := reg.isLimitOrdinal.2.2 β bk
  refine ⟨z,zk,?_⟩
  intro i y iy
  obtain ⟨j,jd,ji⟩ := bij.2 i (af.bound_l iy).1
  have yv := (ran y).mpr ⟨j,(read j y).mpr ⟨jd,i,ji,iy⟩⟩
  exact (bound y yv).elim (fun eq => eq.symm ▸ bz)
    (fun yb => (reg.isCardinal.1.mem zk).transitive β bz y yb)

include hw wk reg tk small order space in
theorem gh_small_correct_rich (C : M.Domain) (club : Oc_club_d κ C) :
    ∃ a, M.mem a X ∧ GhInside a C := by
  obtain ⟨r,rf,rank⟩ := gh_small_order_rank Z reg tk small order
  obtain ⟨a,ha⟩ := gh_correct_of_rank Z hw wk reg rf rank
  exact gh_correct_rich Z reg space ⟨a,(space a).mpr ha⟩ C club

include hw wk reg tk small order space in
theorem gh_small_correct_partition (pair : GhPairPartition (M := M) κ X) :
    GhPartition (M := M) κ X :=
  gh_partition_of_pairs Z hw wk reg (gh_small_correct_rich Z hw wk reg tk small order space)
    (fun a ha => gh_small_assignment_bound Z reg tk small ((space a).mp ha).1) pair

#print axioms gh_limit_spacing
#print axioms gh_omega_ladders
#print axioms gh_correct_of_rank
#print axioms gh_small_order_rank
#print axioms gh_small_assignment_bound
#print axioms gh_small_correct_rich
#print axioms gh_small_correct_partition
end UltimateL.Intro.RankMarker
