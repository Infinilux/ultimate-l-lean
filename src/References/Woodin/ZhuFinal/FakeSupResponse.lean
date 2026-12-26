import UltimateL_WoodinGHDelayedStrategy
import UltimateL_WoodinGHSelectedDelays
import UltimateL_WoodinGHResponseEquations
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

/-- Exact nonexpansive map on the actual Baire carrier. -/
set_predicate GhNoDelay / ghNoDelay_m (w R f) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,R,R) ∧
    ∀ p ∈ w, ∀ x ∈ R, ∀ x' ∈ R, ∀ y ∈ R, ∀ y' ∈ R,
      rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x',y',f) →
      Initial(p,x,x') → Initial(p,y,y')⟫

private theorem double_lt {w i j a b : M.Domain} (hw : M.IsOmega w)
    (hi : M.mem i w) (hj : M.mem j w) (ij : M.mem i j)
    (ha : M.IsOrdinalAddition J a i i) (hb : M.IsOrdinalAddition J b j j) :
    M.mem a b := by
  have ord := hw.members_areOrdinals K
  obtain ⟨p,hp,_⟩ := ZF.ordinalAddition_existsUnique Z J i (ord j hj)
  obtain ⟨q,hq,_⟩ := ZF.ordinalAddition_existsUnique Z J j (ord i hi)
  have eq := Structure.natural_add_comm Z J hw hi hj hp hq
  have ap := ZF.ordinalAddition_isIncreasingOnOrdinals Z J (ord i hi) i j (ord i hi) (ord j hj) ij a p ha hp
  have qb := ZF.ordinalAddition_isIncreasingOnOrdinals Z J (ord j hj) i j (ord i hi) (ord j hj) ij q b hq hb
  exact (ZF.ordinalAddition_isOrdinal Z J (ord j hj) (ord j hj) hb).transitive q qb a (eq ▸ ap)

/-- The full play through II's kth move reads precisely the first k+1
input moves. This is true at every internal natural, not only the
externally standard positions. -/
theorem clock_ii_prefix {w L H k p t b c : M.Domain}
    (clock : GhExactClock Z w L H) (kp : M.SuccessorOf p k)
    (kt : Rd_entry_d k t L) (kb : Rd_entry_d k b H)
    (bc : M.SuccessorOf c b) :
    (∀ i j,Rd_entry_d i j L → M.mem j c → M.mem i p) ∧
    (∀ i j,Rd_entry_d i j H → M.mem i p → M.mem j c) := by
  have hw := clock.turns.hw
  have ord := hw.members_areOrdinals K
  have kwi := clock.turns.left.1.input_mem_of_pairMember kt
  have tw := clock.turns.left.1.output_mem_of_pairMember kt
  have bw := clock.turns.right.1.output_mem_of_pairMember kb
  obtain ⟨t',t'w,ka,t'b⟩ := clock.right_read k b kb
  obtain ⟨u,_,same⟩ := ZF.ordinalAddition_existsUnique Z J k (ord k kwi)
  have eq : t'=t := (same t' ka).trans (same t (clock.left_read k t kt)).symm
  have tb : M.SuccessorOf b t := eq ▸ t'b
  constructor
  · intro i j ij jc
    have iw := clock.turns.left.1.input_mem_of_pairMember ij
    rcases KP.ordinal_trichotomy_l K (ord i iw) (ord k kwi) with eq|ik|ki
    · exact eq.symm ▸ kp.predecessor_mem
    · exact (kp i).mpr (.inl ik)
    · have tj := double_lt Z hw kwi iw ki (clock.left_read k t kt) (clock.left_read i j ij)
      have bj : b=j ∨ M.mem b j := by
        rcases KP.ordinal_trichotomy_l K (ord b bw) (ord j (clock.turns.left.1.output_mem_of_pairMember ij)) with eq|lt|gt
        · exact .inl eq
        · exact .inr lt
        · exact (((tb j).mp gt).elim
            (fun jt=>(KP.mem_irrefl_d K j ((ord j (clock.turns.left.1.output_mem_of_pairMember ij)).transitive t tj j jt)).elim)
            (fun same=>(KP.mem_irrefl_d K t ((Z.1.eq_of_same_members j t same) ▸ tj)).elim))
      rcases (bc j).mp jc with jb|same
      · exact (bj.elim (fun eq=> clock.turns.odd k b kb (eq.symm ▸ clock.turns.even i j ij)) 
          (fun bj=>KP.mem_irrefl_d K j ((ord j (clock.turns.left.1.output_mem_of_pairMember ij)).transitive b bj j jb))).elim
      · exact (clock.turns.odd k b kb ((Z.1.eq_of_same_members j b same) ▸ clock.turns.even i j ij)).elim
  · intro i j ij ip
    rcases (kp i).mp ip with ik|samei
    · obtain ⟨s,sw,ia,sj⟩ := clock.right_read i j ij
      have st := double_lt Z hw (clock.turns.right.1.input_mem_of_pairMember ij) kwi ik ia (clock.left_read k t kt)
      have jt : j=t ∨ M.mem j t := by
        rcases KP.ordinal_trichotomy_l K (ord j (clock.turns.right.1.output_mem_of_pairMember ij)) (ord t tw) with eq|lt|gt
        · exact .inl eq
        · exact .inr lt
        · exact (((sj t).mp gt).elim
            (fun ts=>(KP.mem_irrefl_d K t ((ord t tw).transitive s st t ts)).elim)
            (fun same=>(KP.mem_irrefl_d K s ((Z.1.eq_of_same_members t s same) ▸ st)).elim))
      have jb : M.mem j b := jt.elim (fun eq=>eq.symm ▸ tb.predecessor_mem)
        (fun jt=>(tb j).mpr (.inl jt))
      exact (bc j).mpr (.inl jb)
    · obtain rfl := Z.1.eq_of_same_members i k samei
      exact (clock.turns.right.1.1.2 _ _ _ kb ij) ▸ bc.predecessor_mem

theorem second_response_no_delay {w R T L H σ : M.Domain}
    (real : Baire_d J w R) (finite : Fseq_space_d J w w T)
    (clock : GhExactClock Z w L H) (fn : M.IsSetFunctionFromTo J σ T w) :
    ∃ f, Map (M:=M) w R f ∧ GhNoDelay Z w R f ∧
      ∀ x y,Rd_entry_d x y f →
        ∃ r,M.mem r R ∧ Re_d J L r x ∧ Re_d J H r y ∧ Gm_follows_d J false w σ r := by
  have t := clock.turns
  have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d J true w j) :
      ∃ i,Rd_entry_d (M:=M) i j L := by
    obtain ⟨i,_,ij|ij⟩ := t.cover j jw
    · exact ⟨i,ij⟩
    · exact (t.odd i j ij turn).elim
  have start (x : M.Domain) (xr : M.mem x R) :
      ∃ r,M.IsSetFunctionFromTo J r w w ∧ Re_d J L r x := by
    obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
    exact ⟨r,fr,rx⟩
  obtain ⟨f,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
  refine ⟨f,map,⟨fn0_function_l K map.1,?_⟩,fun x y xy=>((read x y).mp xy).2.2⟩
  intro p pw x _ x' _ y _ y' _ xy x'y' near
  by_cases emp : ∀ i, ¬ M.mem i p
  · exact fun i ip _ _=>(emp i ip).elim
  obtain ⟨k,kw,kp⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z pw
    (Classical.byContradiction fun h=>emp (fun i ip=>h ⟨i,ip⟩))
  obtain ⟨a,aw,ka⟩ := t.left.1.2.2 k kw
  obtain ⟨b,bw,kb⟩ := t.right.1.2.2 k kw
  obtain ⟨c,bc,cw⟩ := real.1.1.2 b bw
  have pref := clock_ii_prefix Z clock kp ka kb bc
  obtain ⟨r,rr,rx,ry,hr⟩ := ((read x y).mp xy).2.2
  obtain ⟨r',rr',rx',ry',hr'⟩ := ((read x' y').mp x'y').2.2
  have agree := follow_agrees_on_prefix Z false real.1 fn ((real.2 r).mp rr) ((real.2 r').mp rr') hr hr' cw (by
    intro j jc turn a ja
    obtain ⟨i,ij⟩ := cover j ((real.1.isOrdinal K).transitive c cw j jc) turn
    obtain ⟨l,il,la⟩ := (rx'.2 i a).mp (near i (pref.1 i j ij jc) a ((rx.2 i a).mpr ⟨j,ij,ja⟩))
    exact t.left.1.1.2 i l j il ij ▸ la)
  intro i ip a ia
  obtain ⟨j,ij,ja⟩ := (ry.2 i a).mp ia
  exact (ry'.2 i a).mpr ⟨j,ij,agree j (pref.2 i j ij ip) a ja⟩

#print axioms clock_ii_prefix
#print axioms second_response_no_delay
end UltimateL.RouteUniform
