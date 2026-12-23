import UltimateL_WoodinGHDecoderTask
import UltimateL_WoodinGHVoteAnswerProfile

/-! Every internally enumerated diagram of atomic real answers survives
on a *single* measure-one set. In particular an entire countable raw-name
chart keeps its atomic matrix, not just each edge separately. What is
not asserted is the chart's exhaust condition for new predecessors. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R E f g P X U G h Q F H C T : M.Domain}

include Z in
set_option maxHeartbeats 650000 in
theorem gh_vote_counted_diagram (vote : GhActualVote (M := M) w R Q G E X U h)
    (enum : Fn0_d w R F) :
    GhSliceLarge (M := M) U R G h fun Y =>
      ∀ i z, Rd_entry_d i z F → (M.mem z Y ↔ M.mem z E) := by
  have u := vote.2.1
  have cc := vote.2.2.1
  have map := vote.2.2.2.2.1
  have red := vote.2.2.2.2.2
  obtainₛ V,un := ⟪X ∪ w⟫
  obtainₛ W,_rel,law := ⟪d,i ∈ V | ∃ z Y, rd_entry0_sat_l(i,z,F) ∧
    GhWordSlice(R,G,h,d,Y) ∧ z ∈ Y⟫ using J
  obtain ⟨B,bu,constant⟩ := gh_word_profile Z u cc W
  have bit {d i z Y} (dd : M.mem d B) (iz : Rd_entry_d i z F)
      (sl : GhWordSlice (M := M) R G h d Y) : Rd_entry_d d i W ↔ M.mem z Y := by
    refine ⟨?_,fun zy => (law d i).mpr ⟨(un d).mpr (.inl (u.1.1 B bu d dd)),
      (un i).mpr (.inr (enum.bound_l iz).1),z,Y,iz,sl,zy⟩⟩
    intro di
    obtain ⟨_,_,z',Y',iz',sl',yes⟩ := (law d i).mp di
    obtain rfl := (fn0_function_l K enum).1.2 i z z' iz iz'
    exact gh_word_slice_unique Z sl' sl ▸ yes
  refine ⟨B,bu,?_⟩
  intro d Y db sl i z iz
  have ext {e T} (eb : M.mem e B) (st : GhWordSlice (M := M) R G h e T) :
      M.mem z T ↔ M.mem z Y :=
    (bit eb iz st).symm.trans ((constant e d eb db i (enum.bound_l iz).1).trans (bit db iz sl))
  have atom := gh_slice_atom Z map red (enum.bound_l iz).2
  refine ⟨fun yes => atom.mpr ⟨B,bu,fun _ _ eb st => (ext eb st).mpr yes⟩,?_⟩
  intro yes
  obtain ⟨A,au,onA⟩ := atom.mp yes
  obtain ⟨D,du,da,db'⟩ := u.1.2.2.2 A B au bu
  obtain ⟨e,ed⟩ := u.2.1 D du
  obtain ⟨T,st⟩ := gh_word_slice Z R G h e
  exact (ext (db' e ed) st).mp (onA e T (da e ed) st)

-- Internally enumerate the ordered pair codes of one sequence of real names.
set_option maxHeartbeats 750000 in
theorem gh_enumerate_chart_atoms (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (names : M.IsSetFunctionFromTo J C w R) :
    ∃ F, Fn0_d w R F ∧ ∀ i j a b z, Rd_entry_d i a C → Rd_entry_d j b C →
      GhCodePair w f g a b z → ∃ n, Rd_entry_d n z F := by
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  obtainₛ (point) F,tab,law := ⟪n ∈ w ↦ z ∈ R | ∃ i j a b,
    rd_entry0_sat_l(n,i,f) ∧ rd_entry0_sat_l(n,j,g) ∧ rd_entry0_sat_l(i,a,C) ∧
    rd_entry0_sat_l(j,b,C) ∧ GhCodePair(w,f,g,a,b,z)⟫ using J
  case value =>
    intro n nw
    obtain ⟨i,iw,ni⟩ := idx.fst.2.1 n nw
    obtain ⟨j,jw,nj⟩ := idx.snd.2.1 n nw
    obtain ⟨a,ar,ia⟩ := names.2.2 i iw
    obtain ⟨b,br,jb⟩ := names.2.2 j jw
    obtain ⟨z,pair⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
    refine ⟨z,(real.2 z).mpr (fn0_function_l K pair.1),⟨i,j,a,b,ni,nj,ia,jb,pair⟩,?_⟩
    rintro y ⟨i',j',a',b',ni',nj',ia',jb',py⟩
    obtain rfl := (fn0_function_l K idx.fst).1.2 n i i' ni ni'
    obtain rfl := (fn0_function_l K idx.snd).1.2 n j j' nj nj'
    obtain rfl := names.1.2 i a a' ia ia'
    obtain rfl := names.1.2 j b b' jb jb'
    exact gh_pair_unique Z idx (rf a (names.output_mem_of_pairMember ia))
      (rf b (names.output_mem_of_pairMember jb)) pair py
  refine ⟨F,fn0_of_function_l K tab,?_⟩
  intro i j a b z ia jb pair
  have iw := names.input_mem_of_pairMember ia
  have jw := names.input_mem_of_pairMember jb
  obtain ⟨n,code⟩ := oc_pair_exists_l J Z ((real.1.isOrdinal K).mem iw) ((real.1.isOrdinal K).mem jw)
  have nw := oc_pair_natural_l J Z real.1 iw jw code
  obtain ⟨ni,nj⟩ := (idx.read n i j).mpr ⟨iw,jw,code⟩
  exact ⟨n,(law n z).mpr ⟨nw,i,j,a,b,ni,nj,ia,jb,pair⟩⟩

theorem gh_vote_chart_atoms (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vote : GhActualVote (M := M) w R Q G E X U h) (chart : GhCountedChart Z w R P T H C)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ z, GhCodePair w f g a b z ∧ M.mem z E) :
    GhSliceLarge (M := M) U R G h fun Y =>
      ∀ P', (∀ a b, Rd_entry_d a b P' ↔ M.mem a R ∧ M.mem b R ∧
          ∃ z, GhCodePair w f g a b z ∧ M.mem z Y) →
        ∀ i j a b s t, Rd_entry_d i s H → Rd_entry_d j t H →
          Rd_entry_d i a C → Rd_entry_d j b C → (Rd_entry_d a b P' ↔ M.mem s t) := by
  obtain ⟨F,fn,cap⟩ := gh_enumerate_chart_atoms Z real idx chart.names
  apply gh_slice_mono (gh_vote_counted_diagram Z vote fn)
  intro Y good P' rd i j a b s t is jt ia jb
  rw [← chart.atoms i j a b s t is jt ia jb,rd,read]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply exists_congr
  intro z
  apply and_congr_right
  intro pair
  obtain ⟨n,nz⟩ := cap i j a b z ia jb pair
  exact good n z nz

/-- For this fixed input chart only its exhaust field remains: all
other obligations transfer jointly on a measure-one set of slices. -/
theorem gh_vote_chart_of_exhaust (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vote : GhActualVote (M := M) w R Q G E X U h) (chart : GhCountedChart Z w R P T H C)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ z, GhCodePair w f g a b z ∧ M.mem z E)
    (exhaust : GhSliceLarge (M := M) U R G h fun Y =>
      ∀ P', (∀ a b, Rd_entry_d a b P' ↔ M.mem a R ∧ M.mem b R ∧
          ∃ z, GhCodePair w f g a b z ∧ M.mem z Y) →
        ∀ i a b, Rd_entry_d i a C → M.mem b R → Rd_entry_d b a P' →
          ∃ j c, Rd_entry_d j c C ∧ GhPredEq R P' c b) :
    GhSliceLarge (M := M) U R G h fun Y =>
      ∀ P', (∀ a b, Rd_entry_d a b P' ↔ M.mem a R ∧ M.mem b R ∧
        ∃ z, GhCodePair w f g a b z ∧ M.mem z Y) → GhCountedChart Z w R P' T H C := by
  have both := (gh_slice_and vote.2.1).mpr ⟨gh_vote_chart_atoms Z real idx vote chart read,exhaust⟩
  exact gh_slice_mono both fun _ ⟨atomic,rest⟩ P' rd =>
    ⟨chart.ground,chart.onto,chart.names,atomic P' rd,rest P' rd⟩

#print axioms gh_vote_chart_of_exhaust
#print axioms gh_vote_counted_diagram
#print axioms gh_enumerate_chart_atoms
#print axioms gh_vote_chart_atoms
end UltimateL.Intro.RankMarker
