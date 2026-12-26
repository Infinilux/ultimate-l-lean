import UBOrdMeasureVote
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive FilterZF Ideal
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate ClockMeet / clockMeet_m (w p m clock A D) in M using Z.1 :=
  ⟪∀ x, x ∈ D ↔ Fn0_d(m,p,x) ∧
    ∀ n ∈ w, rd_entry0_sat_l(n,m,clock) → ∀ E, rd_entry0_sat_l(n,E,A) → x ∈ E⟫

include Z in
/-- For an actual high-completeness homogeneous tower, the
countable witness requests may be made on an arbitrary internal clock,
with repeated levels or gaps. At each level assemble all its
requested measure-one sets by one actual w-indexed intersection.
No uniform choice of witnesses or external enumeration. -/
theorem ordinal_clock_thread {w p κ N clock A C : M.Domain}
    (hw : M.IsOmega w) (wk : M.mem w κ) (clk : Fn0_d w w clock)
    (requests : Fn0_d w C A)
    (rows : ∀ m, M.mem m w → ∃ D U, Rd_entry_d m U N ∧ Rq_words_d m p D ∧
      Maximal_d (ℳ:=M) D U ∧ Ed_complete_d κ D U)
    (uniqueU : ∀ m U V, Rd_entry_d m U N → Rd_entry_d m V N → U=V)
    (large : ∀ n m E, Rd_entry_d n m clock → Rd_entry_d n E A → ∃ U, Rd_entry_d m U N ∧ M.mem E U)
    (thread : ∀ C A, Fn0_d w C A →
      (∀ n E, Rd_entry_d n E A → ∃ U, Rd_entry_d n U N ∧ M.mem E U) →
      ∃ b, Fn0_d w p b ∧ ∀ n E, Rd_entry_d n E A → ∃ r, M.mem r E ∧ Fn0_d n p r ∧ M.MemberSubset r b) :
    ∃ b, Fn0_d w p b ∧ ∀ n m E, Rd_entry_d n m clock → Rd_entry_d n E A →
      ∃ r, M.mem r E ∧ Fn0_d m p r ∧ M.MemberSubset r b := by
  classical
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw p
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z F
  have total m (mw : M.mem m w) : ∃ D, ClockMeet (M:=M) w p m clock A D ∧ M.mem D P ∧ ∃ U, Rd_entry_d m U N ∧ M.mem D U := by
    obtain ⟨X,U,mU,words,ultra,complete⟩ := rows m mw
    have xu : M.mem X U := ultra.1.2.1
    obtainₛ g,gf,law := ⟪n ∈ w ↦ E ∈ U |
       E ∈ U ∧ ((rd_entry0_sat_l(n,m,clock) ∧ rd_entry0_sat_l(n,E,A)) ∨
         (¬ rd_entry0_sat_l(n,m,clock) ∧ E = X))⟫ using I
    case total =>
      intro n nw
      by_cases nm : Rd_entry_d n m clock
      · obtain ⟨E,ec,nE⟩ := requests.2.1 n nw
        obtain ⟨V,mV,ev⟩ := large n m E nm nE
        have eu := uniqueU m V U mV mU ▸ ev
        exact ⟨E,eu,.inl ⟨nm,nE⟩⟩
      · exact ⟨X,xu,.inr ⟨nm,rfl⟩⟩
    case unique =>
      intro n nw E F he hf
      rcases he.2 with h|h
      · rcases hf.2 with h'|h'
        · exact (fn0_function_l K requests).1.2 n E F h.2 h'.2
        · exact (h'.1 h.1).elim
      · rcases hf.2 with h'|h'
        · exact (h.1 h'.1).elim
        · exact h.2.trans h'.2.symm
    obtain ⟨D,du,rd⟩ := complete w wk g (fn0_of_function_l K gf)
    have cm : ClockMeet (M:=M) w p m clock A D := by
      intro x
      refine (rd x).trans ((and_congr_right fun xx=> ?_).trans (and_congr (words x) Iff.rfl))
      constructor
      · intro all n nw nm E nE
        obtain ⟨V,mV,ev⟩ := large n m E nm nE
        have eu := uniqueU m V U mV mU ▸ ev
        exact all n nw E eu ((law n E).mpr ⟨nw,eu,.inl ⟨nm,nE⟩⟩)
      · intro all n nw E eu nE
        rcases ((law n E).mp nE).2.2 with h|h
        · exact all n nw h.1 E h.2
        · exact h.2.symm ▸ xx
    have df : M.MemberSubset D F := fun x xd=>(space x).mpr ⟨m,mw,fn0_function_l K ((cm x).mp xd).1⟩
    exact ⟨D,cm,(pow D).mpr df,U,mU,du⟩
  obtainₛ G,gf,law := ⟪m ∈ w ↦ D ∈ P | D ∈ P ∧ ClockMeet(w,p,m,clock,A,D)⟫ using I
  case total =>
    intro m mw
    obtain ⟨D,cm,dp,U,mU,du⟩ := total m mw
    exact ⟨D,dp,cm⟩
  case unique =>
    intro m mw D E hd he
    exact Z.1.eq_of_same_members D E fun x=>(hd.2 x).trans (he.2 x).symm
  have gU m D (md : Rd_entry_d m D G) : ∃ U, Rd_entry_d m U N ∧ M.mem D U := by
    obtain ⟨C,cm,cp,U,mU,cu⟩ := total m (gf.input_mem_of_pairMember md)
    have eq := Z.1.eq_of_same_members D C fun x=>(((law m D).mp md).2.2 x).trans (cm x).symm
    exact ⟨U,mU,eq.symm ▸ cu⟩
  obtain ⟨b,bf,hit⟩ := thread P G (fn0_of_function_l K gf) gU
  refine ⟨b,bf,fun n m E nm nE=>?_⟩
  obtain ⟨D,_,md⟩ := gf.2.2 m (clk.bound_l nm).2
  obtain ⟨r,rD,rf,rb⟩ := hit m D md
  exact ⟨r,(((law m D).mp md).2.2 r |>.mp rD).2 n (clk.bound_l nm).1 nm E nE,rf,rb⟩
#print axioms ordinal_clock_thread
end UltimateL.HODSeat.UBScaleSource
