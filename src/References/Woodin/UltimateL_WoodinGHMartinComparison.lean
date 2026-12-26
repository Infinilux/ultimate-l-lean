import UltimateL_WoodinGHDelayedStrategy
import UltimateL_WoodinGHResponseEquations
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.CountableChoice

/-! The ordinal comparison games used for the Moschovakis scale in
Martin–Steel, *The tree of a Moschovakis scale is homogeneous*, §1.
All move histories, response maps, and eventually the compared norm
values belong to the model. In particular the clock is the native ω. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhMSNonexpansive / ghMSNonexpansive_m (w R f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,R,R) ∧
    ∀ p ∈ w, ∀ x ∈ R, ∀ x' ∈ R, ∀ y ∈ R, ∀ y' ∈ R,
      rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x',y',f) →
      Initial(p,x,x') → Initial(p,y,y')⟫

private theorem gh_ms_even_increase {w L H i j n m : M.Domain}
    (clock : GhExactClock Z w L H) (ij : M.mem i j)
    (in' : Rd_entry_d i n L) (jm : Rd_entry_d j m L) : M.mem n m := by
  let hw := clock.turns.hw
  have ord := hw.members_areOrdinals K
  have io := ord i (clock.turns.left.1.input_mem_of_pairMember in')
  have jo := ord j (clock.turns.left.1.input_mem_of_pairMember jm)
  obtain ⟨p,hp,_⟩ := ZF.ordinalAddition_existsUnique Z I i jo
  obtain ⟨q,hq,_⟩ := ZF.ordinalAddition_existsUnique Z I j io
  have eq := Structure.natural_add_comm Z I hw
    (clock.turns.left.1.input_mem_of_pairMember in')
    (clock.turns.left.1.input_mem_of_pairMember jm) hp hq
  have np := ZF.ordinalAddition_isIncreasingOnOrdinals Z I io i j io jo ij n p
    (clock.left_read i n in') hp
  have qm := ZF.ordinalAddition_isIncreasingOnOrdinals Z I jo i j io jo ij q m hq
    (clock.left_read j m jm)
  exact (ZF.ordinalAddition_isOrdinal Z I jo jo (clock.left_read j m jm)).transitive q qm n (eq ▸ np)

private theorem gh_ms_even_index_le {w L H i j n m b e : M.Domain}
    (clock : GhExactClock Z w L H) (in' : Rd_entry_d i n L) (im : Rd_entry_d i m H)
    (mb : M.SuccessorOf b m) (je : Rd_entry_d j e L) (eb : M.mem e b) :
    i = j ∨ M.mem j i := by
  have hw := clock.turns.hw
  have ord := hw.members_areOrdinals K
  have io := ord i (clock.turns.left.1.input_mem_of_pairMember in')
  have jo := ord j (clock.turns.left.1.input_mem_of_pairMember je)
  have em : M.mem e m := ((mb e).mp eb).resolve_right (fun em =>
    clock.turns.odd i m im ((Z.1.eq_of_same_members e m em) ▸ clock.turns.even j e je))
  obtain ⟨t,_,it,tm⟩ := clock.right_read i m im
  obtain ⟨_,_,same⟩ := ZF.ordinalAddition_existsUnique Z I i io
  have eqtn : t = n := (same t it).trans (same n (clock.left_read i n in')).symm
  have tm' : M.SuccessorOf m n := eqtn ▸ tm
  rcases KP.ordinal_trichotomy_l K io jo with h|h|h
  · exact .inl h
  · have ne := gh_ms_even_increase Z clock h in' je
    rcases (tm' e).mp em with he|he
    · exact (KP.mem_irrefl_d K n ((ord n (clock.turns.left.1.output_mem_of_pairMember in')).transitive e he n ne)).elim
    · exact (KP.mem_irrefl_d K n ((Z.1.eq_of_same_members e n he) ▸ ne)).elim
  · exact .inr h

set_option maxHeartbeats 1200000 in
/- The second player's response map preserves synchronized input
prefixes. In contrast, the first player's response raises the length
by one, as proved in `gh_first_response_one_delay`. -/
set_option maxHeartbeats 1200000 in
theorem gh_ms_second_response {w R T L H σ : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w T) (clock : GhExactClock Z w L H)
    (fn : M.IsSetFunctionFromTo I σ T w) :
    ∃ f, GhMSNonexpansive Z w R f ∧
      ∀ x y, Rd_entry_d x y f →
        ∃ r, M.mem r R ∧ Re_d I L r x ∧ Re_d I H r y ∧ Gm_follows_d I false w σ r := by
  let turns := clock.turns
  have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d I true w j) :
      ∃ i, Rd_entry_d i j L := by
    obtain ⟨i,_,ij|ij⟩ := turns.cover j jw
    · exact ⟨i,ij⟩
    · exact (turns.odd i j ij turn).elim
  have start (x : M.Domain) (xr : M.mem x R) : ∃ q, M.IsSetFunctionFromTo I q w w ∧ Re_d I L q x := by
    obtain ⟨q,qf,qx,_⟩ := turns.join ((real.2 x).mp xr) ((real.2 x).mp xr)
    exact ⟨q,qf,qx⟩
  obtain ⟨f,map,read⟩ := winning_response_map Z false real finite turns.left.1 turns.right.1
    turns.lowL turns.even cover fn start
  refine ⟨f,⟨fn0_function_l K map.1,?_⟩,fun x y xy => ((read x y).mp xy).2.2⟩
  intro p pw x _ x' _ y _ y' _ xy xy' near i ip a ia
  have iw := (real.1.isOrdinal K).transitive p pw i ip
  obtain ⟨m,mw,im⟩ := turns.right.1.2.2 i iw
  obtain ⟨n,_,in'⟩ := turns.left.1.2.2 i iw
  obtain ⟨b,mb,bw⟩ := real.1.1.2 m mw
  obtain ⟨r,rr,rx,ry,playing⟩ := ((read x y).mp xy).2.2
  obtain ⟨r',rr',rx',ry',playing'⟩ := ((read x' y').mp xy').2.2
  have agree := follow_agrees_on_prefix Z false real.1 fn ((real.2 r).mp rr) ((real.2 r').mp rr')
    playing playing' bw (by
      intro e eb turn c ec
      obtain ⟨j,je⟩ := cover e ((real.1.isOrdinal K).transitive b bw e eb) turn
      have jp : M.mem j p := (gh_ms_even_index_le Z clock in' im mb je eb).elim
        (fun eq => eq ▸ ip) (fun ji => ((real.1.isOrdinal K).mem pw).transitive i ip j ji)
      obtain ⟨e',je',e'c⟩ := (rx'.2 j c).mp (near j jp c ((rx.2 j c).mpr ⟨e,je,ec⟩))
      exact turns.left.1.1.2 j e' e je' je ▸ e'c)
  obtain ⟨m',im',ma⟩ := (ry.2 i a).mp ia
  have mm := turns.right.1.1.2 i m' m im' im
  exact (ry'.2 i a).mpr ⟨m,im,agree m mb.predecessor_mem a (mm ▸ ma)⟩

set_predicate GhMSWeak / ghMSWeak_m (f A B) in M using Z.1 :=
  ⟪∀ x y α β, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,α,A) →
    rd_entry0_sat_l(y,β,B) → (Formula.satisfies_extensionalEq_iff_eq(α,β) ∨ α ∈ β)⟫

set_predicate GhMSStrict / ghMSStrict_m (f A B) in M :=
  ⟪∀ x y α β, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,α,A) →
    rd_entry0_sat_l(y,β,B) → α ∈ β⟫

set_predicate GhMSCompare / ghMSCompare_m (w R A B) in M using Z, Z.1 :=
  ⟪∃ f, GhMSNonexpansive(w,R,f) ∧ GhMSWeak(f,A,B)⟫

private set_predicate GhMSPay / ghMSPay_m (R L H A B r) in M using I, Z.1 :=
  ⟪∃ x ∈ R, ∃ y ∈ R, Re_d(L,r,x) ∧ Re_d(H,r,y) ∧
    ∃ α β, rd_entry0_sat_l(x,α,A) ∧ rd_entry0_sat_l(y,β,B) ∧ (Formula.satisfies_extensionalEq_iff_eq(α,β) ∨ α ∈ β)⟫

/- The winning weak comparison strategy gives a nonexpansive map.
If comparison fails, determinacy supplies a *strictly delayed* map
in the opposite direction, with strictly reversed norm inequality. -/
set_option maxHeartbeats 1600000 in
theorem gh_ms_compare_determined {w R δ A B : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (ord : M.IsOrdinal δ)
    (aF : M.IsSetFunctionFromTo I A R δ) (bF : M.IsSetFunctionFromTo I B R δ) :
    GhMSCompare Z w R A B ∨ ∃ f, GhOneDelay Z w R f ∧ GhMSStrict f B A := by
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  obtainₛ P,pay := ⟪r ∈ R | ¬ GhMSPay(R,L,H,A,B,r)⟫ using I
  rcases (ad_iff_l I Z.1 real finite).mp ad P (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · obtain ⟨f,_,slow,read⟩ := gh_first_response_one_delay Z real finite clock fn
    refine .inr ⟨f,slow,fun y x β α yx yβ xα => ?_⟩
    obtain ⟨r,rr,ry,rx,playing⟩ := read y x yx
    rcases KP.ordinal_trichotomy_l K (ord.mem (aF.output_mem_of_pairMember xα))
        (ord.mem (bF.output_mem_of_pairMember yβ)) with eq|lt|gt
    · exact (((pay r).mp (win r rr playing)).2 ⟨x,aF.input_mem_of_pairMember xα,
        y,bF.input_mem_of_pairMember yβ,rx,ry,α,β,xα,yβ,.inl eq⟩).elim
    · exact (((pay r).mp (win r rr playing)).2 ⟨x,aF.input_mem_of_pairMember xα,
        y,bF.input_mem_of_pairMember yβ,rx,ry,α,β,xα,yβ,.inr lt⟩).elim
    · exact gt
  · obtain ⟨f,lips,read⟩ := gh_ms_second_response Z real finite clock fn
    refine .inl ⟨f,lips,fun x y α β xy xα yβ => ?_⟩
    obtain ⟨r,rr,rx,ry,playing⟩ := read x y xy
    have yes : GhMSPay Z R L H A B r := Classical.byContradiction (fun no =>
      win r rr playing ((pay r).mpr ⟨rr,no⟩))
    obtain ⟨x',_,y',_,rx',ry',α',β',xα',yβ',le⟩ := yes
    obtain rfl := re_unique_l I Z.1 rx' rx
    obtain rfl := re_unique_l I Z.1 ry' ry
    obtain rfl := aF.1.2 _ _ _ xα' xα
    obtain rfl := bF.1.2 _ _ _ yβ' yβ
    exact le

private set_predicate GhMSEqual / ghMSEqual_m (a b) in M using Z.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

theorem gh_ms_compare_reflexive {w R δ A : M.Domain} (aF : M.IsSetFunctionFromTo I A R δ) :
    GhMSCompare Z w R A A := by
  obtainₛ (point) f,fn,identity := ⟪x ∈ R ↦ y ∈ R | GhMSEqual(x,y)⟫ using I
  case value => exact fun x xr => ⟨x,xr,rfl,fun _ h => h⟩
  refine ⟨f,⟨fn,?_⟩,?_⟩
  · intro p _ x _ x' _ y _ y' _ xy xy' near
    obtain rfl := ((identity x y).mp xy).2
    obtain rfl := ((identity x' y').mp xy').2
    exact near
  · intro x y α β xy xα yβ
    obtain rfl := ((identity x y).mp xy).2
    exact .inl (aF.1.2 _ _ _ xα yβ)

theorem gh_ms_compare_trans {w R δ A B C : M.Domain} (ord : M.IsOrdinal δ)
    (mid : M.IsSetFunctionFromTo I B R δ) (fin : M.IsSetFunctionFromTo I C R δ)
    (ab : GhMSCompare Z w R A B) (bc : GhMSCompare Z w R B C) :
    GhMSCompare Z w R A C := by
  obtain ⟨f,ff,wf⟩ := ab
  obtain ⟨g,gf,wg⟩ := bc
  obtainₛ h,hf,read := ⟪x ∈ R ↦ z ∈ R |
    z ∈ R ∧ ∃ y ∈ R, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,z,g)⟫ using I
  case total =>
    intro x xr
    obtain ⟨y,yr,xy⟩ := ff.1.2.2 x xr
    obtain ⟨z,zr,yz⟩ := gf.1.2.2 y yr
    exact ⟨z,zr,y,yr,xy,yz⟩
  case unique =>
    rintro x _ z z' ⟨_,y,_,xy,yz⟩ ⟨_,y',_,xy',y'z'⟩
    obtain rfl := ff.1.1.2 _ _ _ xy xy'
    exact gf.1.1.2 _ _ _ yz y'z'
  refine ⟨h,⟨hf,?_⟩,?_⟩
  · intro p pw x xr x' xr' z zr z' zr' xz xz' near
    obtain ⟨_,_,y,yr,xy,yz⟩ := (read x z).mp xz
    obtain ⟨_,_,y',yr',xy',y'z'⟩ := (read x' z').mp xz'
    exact gf.2 p pw y yr y' yr' z zr z' zr' yz y'z' (ff.2 p pw x xr x' xr' y yr y' yr' xy xy' near)
  · intro x z α γ xz xα zγ
    obtain ⟨_,_,y,yr,xy,yz⟩ := (read x z).mp xz
    obtain ⟨β,_,yβ⟩ := mid.2.2 y yr
    rcases wf x y α β xy xα yβ with rfl|lt
    · exact wg y z α γ yz yβ zγ
    rcases wg y z β γ yz yβ zγ with rfl|lt'
    · exact .inr lt
    · exact .inr ((ord.mem (fin.output_mem_of_pairMember zγ)).transitive β lt' α lt)

theorem gh_ms_compare_total {w R δ A B : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (ord : M.IsOrdinal δ)
    (aF : M.IsSetFunctionFromTo I A R δ) (bF : M.IsSetFunctionFromTo I B R δ) :
    GhMSCompare Z w R A B ∨ GhMSCompare Z w R B A := by
  rcases gh_ms_compare_determined Z real ad ord aF bF with yes|⟨f,delay,strict⟩
  · exact .inl yes
  · refine .inr ⟨f,⟨delay.1,?_⟩,fun x y α β xy xα yβ => .inr (strict x y α β xy xα yβ)⟩
    intro p pw x xr x' xr' y yr y' yr' xy xy' h i ip a ia
    obtain ⟨q,pq,qw⟩ := real.1.1.2 p pw
    exact delay.2 p pw q qw pq x xr x' xr' y yr y' yr' xy xy' h i ((pq i).mpr (.inl ip)) a ia

private set_predicate GhMSDescendingMap / ghMSDescendingMap_m (w R X F i f) in M using Z, Z.1 :=
  ⟪GhOneDelay(w,R,f) ∧ ∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ A ∈ X, ∃ B ∈ X, rd_entry0_sat_l(i,A,F) ∧ rd_entry0_sat_l(j,B,F) ∧ GhMSStrict(f,B,A)⟫

/- A descending sequence in the game comparison would supply a
countable sequence of strictly delayed winning responses. Their one
actual simultaneous fixed chart yields descending ordinal values. -/
set_option maxHeartbeats 2300000 in
theorem gh_ms_compare_wellfounded {w R δ X D : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (ord : M.IsOrdinal δ)
    (func : ∀ A, M.mem A X → M.IsSetFunctionFromTo I A R δ)
    (below : ∀ A B, Rd_entry_d B A D → ¬ GhMSCompare Z w R A B) : Wf_rel_d X D := by
  apply wf_of_no_desc_l Z dc
  intro F ff desc
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z I R R
  obtainₛ U,un := ⟪w ∪ Y⟫
  obtainₛ C,_rel,read := ⟪i,f ∈ U | i ∈ w ∧ f ∈ Y ∧ GhMSDescendingMap(w,R,X,F,i,f)⟫ using I
  have init i (iw : M.mem i w) : ∃ f, M.mem f Y ∧ Rd_entry_d i f C := by
    obtain ⟨j,ji,jw⟩ := real.1.1.2 i iw
    obtain ⟨A,ax,iA⟩ := ff.2.1 i iw
    obtain ⟨B,bx,jB⟩ := ff.2.1 j jw
    rcases gh_ms_compare_determined Z real ad ord (func A ax) (func B bx) with h|h
    · exact (below A B (desc i j A B ji iA jB) h).elim
    obtain ⟨f,delay,lt⟩ := h
    have fy := (space f).mpr delay.1
    exact ⟨f,fy,(read i f).mpr ⟨(un i).mpr (.inl iw),(un f).mpr (.inr fy),iw,fy,
      delay,j,jw,ji,A,ax,B,bx,iA,jB,lt⟩⟩
  obtain ⟨S,sf,sel⟩ := dc_uniformize_l Z real.1 dc init
  have slow i f (if' : Rd_entry_d i f S) : GhOneDelay Z w R f :=
    ((read i f).mp (sel i f if')).2.2.2.2.1
  obtain ⟨L,lf,fixed⟩ := gh_solve_response_equations Z real (fn0_function_l K sf)
    (fun i f if' => (slow i f if').1)
    (fun i f p q x x' y y' if' pw qp xy xy' near => by
      obtain ⟨q',pq',q'w⟩ := real.1.1.2 p pw
      have qw := (pq'.eq Z.1 qp) ▸ q'w
      have ff := (slow i f if').1
      exact (slow i f if').2 p pw q qw qp x (ff.input_mem_of_pairMember xy)
        x' (ff.input_mem_of_pairMember xy') y (ff.output_mem_of_pairMember xy)
        y' (ff.output_mem_of_pairMember xy') xy xy' near)
  obtainₛ V,value := ⟪α ∈ δ | ∃ i ∈ w, ∃ A ∈ X, ∃ x ∈ R,
    rd_entry0_sat_l(i,A,F) ∧ rd_entry0_sat_l(i,x,L) ∧ rd_entry0_sat_l(x,α,A)⟫
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨A,ax,oA⟩ := ff.2.1 o ow
  obtain ⟨x,xr,ox⟩ := lf.2.2 o ow
  obtain ⟨α,aδ,xα⟩ := (func A ax).2.2 x xr
  obtain ⟨a,av,min⟩ := KP.mem_minimal_exists_d K ⟨α,(value α).mpr ⟨aδ,o,ow,A,ax,x,xr,oA,ox,xα⟩⟩
  obtain ⟨_,i,iw,B,bx,y,_,iB,iy,ya⟩ := (value a).mp av
  obtain ⟨j,ji,jw⟩ := real.1.1.2 i iw
  obtain ⟨f,_,if'⟩ := sf.2.1 i iw
  obtain ⟨_,k,_,ki,B',_,C',cx2,iB',kC',lt⟩ := ((read i f).mp (sel i f if')).2.2.2.2
  obtain rfl := ji.eq Z.1 ki
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ iB' iB
  obtain ⟨z,zr,jz⟩ := lf.2.2 j jw
  obtain ⟨c,cδ,zc⟩ := (func C' cx2).2.2 z zr
  obtain ⟨t,_,zt⟩ := (slow i f if').1.2.2 z zr
  have it := fixed i j f z t ji if' jz zt
  obtain rfl := lf.1.2 _ _ _ it iy
  exact min c ((value c).mpr ⟨cδ,j,jw,C',cx2,z,zr,kC',jz,zc⟩) (lt z t c a zt zc ya)

/- The two comparison graphs are internal sets. The strict graph is
well-founded in the sense of the model, not necessarily externally. -/
set_option maxHeartbeats 1400000 in
theorem gh_ms_comparison_order {w R δ X : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (ord : M.IsOrdinal δ)
    (func : ∀ A, M.mem A X → M.IsSetFunctionFromTo I A R δ) :
    ∃ N D, M.IsSetRelationOn I N X ∧ M.IsSetRelationOn I D X ∧
      (∀ A B, Rd_entry_d A B N ↔ M.mem A X ∧ M.mem B X ∧ GhMSCompare Z w R A B) ∧
      (∀ A B, Rd_entry_d A B D ↔ Rd_entry_d A B N ∧ ¬ Rd_entry_d B A N) ∧
      (∀ A, M.mem A X → Rd_entry_d A A N) ∧
      (∀ A B C, Rd_entry_d A B N → Rd_entry_d B C N → Rd_entry_d A C N) ∧
      (∀ A B, M.mem A X → M.mem B X → Rd_entry_d A B N ∨ Rd_entry_d B A N) ∧
      Wf_rel_d X D := by
  obtainₛ N,nr,read := ⟪A,B ∈ X | GhMSCompare(w,R,A,B)⟫ using I
  obtainₛ D,dr,dread := ⟪A,B ∈ X | rd_entry0_sat_l(A,B,N) ∧ ¬ rd_entry0_sat_l(B,A,N)⟫ using I
  have law A B : Rd_entry_d A B D ↔ Rd_entry_d A B N ∧ ¬ Rd_entry_d B A N := by
    refine (dread A B).trans ⟨fun h => h.2.2,fun h => ?_⟩
    obtain ⟨ax,bx,_⟩ := (read A B).mp h.1
    exact ⟨ax,bx,h⟩
  refine ⟨N,D,nr,dr,read,law,?_ ,?_ ,?_ ,gh_ms_compare_wellfounded Z real ad dc ord func ?_⟩
  · intro A ax
    exact (read A A).mpr ⟨ax,ax,gh_ms_compare_reflexive Z (func A ax)⟩
  · intro A B C ab bc
    obtain ⟨ax,bx,a⟩ := (read A B).mp ab
    obtain ⟨_,cx,b⟩ := (read B C).mp bc
    exact (read A C).mpr ⟨ax,cx,gh_ms_compare_trans Z ord (func B bx) (func C cx) a b⟩
  · intro A B ax bx
    rcases gh_ms_compare_total Z real ad ord (func A ax) (func B bx) with h|h
    · exact .inl ((read A B).mpr ⟨ax,bx,h⟩)
    · exact .inr ((read B A).mpr ⟨bx,ax,h⟩)
  · intro A B ba ab
    obtain ⟨bN,no⟩ := (law B A).mp ba
    obtain ⟨bx,ax,_⟩ := (read B A).mp bN
    exact no ((read A B).mpr ⟨ax,bx,ab⟩)

#print axioms gh_ms_second_response
#print axioms gh_ms_compare_determined
#print axioms gh_ms_compare_reflexive
#print axioms gh_ms_compare_trans
#print axioms gh_ms_compare_total
#print axioms gh_ms_compare_wellfounded
#print axioms gh_ms_comparison_order
end UltimateL.Intro.RankMarker
