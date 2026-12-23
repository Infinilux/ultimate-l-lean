import UltimateL_WoodinGHResponseEquations
import UltimateL_WoodinGHDelayedStrategy
import UltimateL_WoodinGHTailDigits

/-! Theorem 1.1 Claim 4 footnote 5, Martin--Steel. Each given genuine
II strategy is run against the next strategy's output PRECEDED by the
given code digit. The one-turn delay so introduced permits all countably
many real games to run simultaneously inside the model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I E O z : M.Domain} (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (zero : ∀ c, ¬ M.mem c z) (zw : M.mem z w)

include Z real clock in
private theorem ms_even_lt {i p a b : M.Domain} (ia : Rd_entry_d i a E)
    (pb : Rd_entry_d p b E) : M.mem a b ↔ M.mem i p := by
  let ow := real.1.isOrdinal K
  have iw := clock.turns.left.1.input_mem_of_pairMember ia
  have pw := clock.turns.left.1.input_mem_of_pairMember pb
  have f {u v c d} (uw : M.mem u w) (vw : M.mem v w) (uv : M.mem u v)
      (uc : Rd_entry_d u c E) (vd : Rd_entry_d v d E) : M.mem c d := by
    obtain ⟨h,uh,_⟩ := ZF.ordinalAddition_existsUnique Z J u (ow.mem vw)
    obtain ⟨h',vh,_⟩ := ZF.ordinalAddition_existsUnique Z J v (ow.mem uw)
    obtain rfl := Structure.natural_add_comm Z J real.1 uw vw uh vh
    have l := ZF.ordinalAddition_isIncreasingOnOrdinals Z J (ow.mem uw) u v (ow.mem uw) (ow.mem vw)
      uv c h (clock.left_read _ _ uc) uh
    have r := ZF.ordinalAddition_isIncreasingOnOrdinals Z J (ow.mem vw) u v (ow.mem uw) (ow.mem vw)
      uv h d vh (clock.left_read _ _ vd)
    exact (ow.mem (clock.turns.left.1.output_mem_of_pairMember vd)).transitive h r c l
  refine ⟨fun ab => ?_,fun ip => f iw pw ip ia pb⟩
  rcases ow.compare_eq_l Z.1 iw pw with rfl|ip|pi
  · exact (KP.mem_irrefl_d K b ((clock.turns.left.1.1.2 _ _ _ ia pb) ▸ ab)).elim
  · exact ip
  · exact (KP.mem_irrefl_d K b ((ow.mem (clock.turns.left.1.output_mem_of_pairMember pb)).transitive
      a ab b (f pw iw pi pb ia))).elim

include Z real clock in
private theorem ms_second_causal {S x x' y y' p : M.Domain} (fn : M.IsSetFunctionFromTo J S I w)
    (pw : M.mem p w) (a : Response Z false w R E O S x y) (b : Response Z false w R E O S x' y')
    (near : Initial (M:=M) p x x') : Initial (M:=M) p y y' := by
  let t := clock.turns
  have ow := real.1.isOrdinal K
  obtain ⟨n,nw,pn⟩ := t.left.1.2.2 p pw
  obtain ⟨r,rr,rx,ry,fl⟩ := a
  obtain ⟨r',rr',rx',ry',fl'⟩ := b
  have matchprefix := follow_agrees_on_prefix Z false real.1 fn ((real.2 r).mp rr) ((real.2 r').mp rr') fl fl' nw (by
    intro j jn turn d jd
    obtain ⟨i,_,ij|ij⟩ := t.cover j (ow.transitive n nw j jn)
    · obtain ⟨v,iv,vd⟩ := (rx'.2 i d).mp (near i ((ms_even_lt Z real clock ij pn).mp jn)
        d ((rx.2 i d).mpr ⟨j,ij,jd⟩))
      exact (t.left.1.1.2 _ _ _ iv ij) ▸ vd
    · exact (t.odd i j ij turn).elim)
  intro i ip d id'
  obtain ⟨j,ij,jd⟩ := (ry.2 i d).mp id'
  obtain ⟨c,cw,ic⟩ := t.left.1.2.2 i (ow.transitive p pw i ip)
  obtain ⟨c',_,add,sj⟩ := clock.right_read i j ij
  obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z J i (ow.mem (t.left.1.input_mem_of_pairMember ic))
  obtain rfl : c'=c := (unique _ add).trans (unique _ (clock.left_read _ _ ic)).symm
  have cn := (ms_even_lt Z real clock ic pn).mpr ip
  have jn : M.mem j n := by
    have o := ow.mem nw
    rcases ow.compare_eq_l Z.1 (t.right.1.output_mem_of_pairMember ij) nw with eq|lt|gt
    · exact (t.odd i j ij (eq.symm ▸ t.even p n pn)).elim
    · exact lt
    · rcases (sj n).mp gt with nc|nc
      · exact (KP.mem_irrefl_d K n (o.transitive _ cn n nc)).elim
      · exact (KP.mem_irrefl_d K n ((Z.1.eq_of_same_members n _ nc).symm ▸ cn)).elim
  exact (ry'.2 i d).mpr ⟨j,ij,matchprefix j jn d jd⟩

set_predicate GhMSHead / ghMSHead_m (z d x u) in M :=
  ⟪rd_entry0_sat_l(z,d,u) ∧ GhTailPair(x,u)⟫

include Z real zero in
private theorem ms_heads_agree {d x x' u u' p q : M.Domain}
    (xf : Fn0_d w w x) (uf : Fn0_d w w u) (u'f : Fn0_d w w u')
    (head : GhMSHead (M:=M) z d x u) (head' : GhMSHead (M:=M) z d x' u')
    (pw : M.mem p w) (sp : M.SuccessorOf q p) (near : Initial (M:=M) p x x') :
    Initial (M:=M) q u u' := by
  intro j jq a ja
  by_cases empty : ∀ k, ¬ M.mem k j
  · obtain rfl := Z.1.eq_of_same_members j z (fun k => ⟨fun h => (empty k h).elim,fun h => (zero k h).elim⟩)
    exact (fn0_function_l K uf).1.2 _ _ _ head.1 ja ▸ head'.1
  · have ne : ∃ i, M.mem i j := Classical.byContradiction fun no => empty (fun i h => no ⟨i,h⟩)
    have jw := (uf.bound_l ja).1
    obtain ⟨i,iw,sj⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z jw ne
    have ip : M.mem i p := by
      rcases (sp j).mp jq with jp | eq
      · exact ((real.1.isOrdinal K).mem pw).transitive j jp i sj.predecessor_mem
      · exact (Z.1.eq_of_same_members j p eq) ▸ sj.predecessor_mem
    obtain ⟨c,_,ic⟩ := xf.2.1 i iw
    obtain ⟨b,_,jb⟩ := u'f.2.1 j jw
    exact ((head'.2 i j c b sj (near i ip c ic) jb).symm.trans (head.2 i j c a sj ic ja)) ▸ jb

set_predicate GhMSPrepared / ghMSPrepared_m (w R E O S z d x y) in M using Z, J, Z.1 :=
  ⟪∃ u ∈ R, GhMSHead(z,d,x,u) ∧ Response[false] (w,R,E,O,S,u,y)⟫

include Z real fs clock zero zw in
private theorem ms_prepare {d S : M.Domain} (dw : M.mem d w) (fn : M.IsSetFunctionFromTo J S I w) :
    ∃ f, M.IsSetFunctionFromTo J f R R ∧
      (∀ x y, Rd_entry_d x y f ↔ M.mem x R ∧ M.mem y R ∧ GhMSPrepared Z w R E O S z d x y) ∧
      ∀ p q x x' y y', M.mem p w → M.SuccessorOf q p → Rd_entry_d x y f → Rd_entry_d x' y' f →
        Initial (M:=M) p x x' → Initial (M:=M) q y y' := by
  let t := clock.turns
  have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d J true w j) :
      ∃ i, Rd_entry_d i j E := by
    obtain ⟨i,_,ij|ij⟩ := t.cover j jw
    · exact ⟨i,ij⟩
    · exact (t.odd i j ij turn).elim
  have start (x : M.Domain) (xr : M.mem x R) :
      ∃ r, M.IsSetFunctionFromTo J r w w ∧ Re_d J E r x := by
    obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
    exact ⟨r,fr,rx⟩
  obtain ⟨g,map,graph⟩ := winning_response_map Z false real fs t.left.1 t.right.1 t.lowL t.even cover fn start
  obtainₛ (point) f,ff,read := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSPrepared(w,R,E,O,S,z,d,x,y)⟫ using J
  case total =>
    intro x xr
    have xf := fn0_of_function_l K ((real.2 x).mp xr)
    obtain ⟨u,uf,tail,head⟩ := gh_cons Z real.1 xf zero zw dw
    have ur := (real.2 u).mpr (fn0_function_l K uf)
    obtain ⟨y,yr,uy⟩ := map.1.2.1 u ur
    exact ⟨y,yr,u,ur,⟨head,tail⟩,((graph u y).mp uy).2.2⟩
  case unique =>
    rintro x xr y y' ⟨yr,u,ur,head,us⟩ ⟨yr',v,vr,head',vs⟩
    have xf := fn0_of_function_l K ((real.2 x).mp xr)
    have uf := fn0_of_function_l K ((real.2 u).mp ur)
    have vf := fn0_of_function_l K ((real.2 v).mp vr)
    have eq : u=v := by
      apply Fn0_d.ext_l Z.1 uf vf
      intro i iw
      obtain ⟨p,sp,_⟩ := real.1.1.2 i iw
      obtain ⟨b,_,ib⟩ := uf.2.1 i iw
      exact ⟨b,ib,ms_heads_agree Z real zero xf uf vf head head' iw sp
        (fun _ _ _ h => h) i sp.predecessor_mem b ib⟩
    exact (fn0_function_l K map.1).1.2 _ _ _ (eq ▸ (graph u y).mpr ⟨ur,yr,us⟩) ((graph v y').mpr ⟨vr,yr',vs⟩)
  refine ⟨f,ff,read,?_⟩
  intro p q x x' y y' pw sp xy xy' near
  obtain ⟨xr,_,u,ur,head,g1⟩ := (read x y).mp xy
  obtain ⟨_,_,v,vr,head',g2⟩ := (read x' y').mp xy'
  obtain ⟨q',sp',qw⟩ := real.1.1.2 p pw
  obtain rfl := sp.eq Z.1 sp'
  exact ms_second_causal Z real clock fn qw g1 g2
    (ms_heads_agree Z real zero (fn0_of_function_l K ((real.2 x).mp xr))
      (fn0_of_function_l K ((real.2 u).mp ur)) (fn0_of_function_l K ((real.2 v).mp vr)) head head' pw sp near)

set_predicate GhMSOperator / ghMSOperator_m (w R E O S z d f) in M using Z, J, Z.1 :=
  ⟪∀ x y, rd_entry0_sat_l(x,y,f) ↔ x ∈ R ∧ y ∈ R ∧ GhMSPrepared(w,R,E,O,S,z,d,x,y)⟫

include Z real fs clock in
/-- Footnote 5: the internal array of simultaneous real outputs exists for any
sequence of actual second-player strategies. In game n the opponent starts
with σ(n) and continues with the output of game n+1; the strategy plays
the output of game n. No run, winning inequality or prior array of
self-maps on Baire space is a hypothesis. -/
theorem gh_martin_simultaneous_strategies {σ S Y : M.Domain}
    (sf : Fn0_d w w σ) (sel : Fn0_d w Y S)
    (strats : ∀ n s, Rd_entry_d n s S → M.IsSetFunctionFromTo J s I w) :
    ∃ z, (∀ c, ¬ M.mem c z) ∧ ∃ L, Fn0_d w R L ∧
      ∀ n m s x y d, M.SuccessorOf m n → Rd_entry_d n s S →
        Rd_entry_d m x L → Rd_entry_d n y L → Rd_entry_d n d σ →
        ∃ u r, M.mem u R ∧ M.mem r R ∧ GhMSHead (M:=M) z d x u ∧
          Re_d J E r u ∧ Re_d J O r y ∧ Gm_follows_d J false w s r := by
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨Pool,ps⟩ := ZF.exists_functionSpace Z J R R
  have feq {d s f g : M.Domain} (ff : M.IsSetFunctionFromTo J f R R) (gf : M.IsSetFunctionFromTo J g R R)
      (h : GhMSOperator Z w R E O s z d f) (k : GhMSOperator Z w R E O s z d g) : f=g := by
    exact ff.1.1.eq_of_pairMember_iff Z.1 gf.1.1 (fun x y => (h x y).trans (k x y).symm)
  obtainₛ F,ff,fr := ⟪i ∈ w ↦ f ∈ Pool | f ∈ Pool ∧ ∃ d s,
    rd_entry0_sat_l(i,d,σ) ∧ rd_entry0_sat_l(i,s,S) ∧ GhMSOperator(w,R,E,O,s,z,d,f)⟫ using J
  case total =>
    intro i iw
    obtain ⟨s,_,is'⟩ := sel.2.1 i iw
    obtain ⟨d,dw,id'⟩ := sf.2.1 i iw
    obtain ⟨f,ft,law,_⟩ := ms_prepare Z real fs clock zero zw dw (strats _ _ is')
    exact ⟨f,(ps _).mpr ft,d,s,id',is',law⟩
  case unique =>
    rintro i _ f g ⟨fp,d,s,id',is',hl⟩ ⟨gp,d',s',id'',is'',hr⟩
    obtain rfl := (fn0_function_l K sf).1.2 _ _ _ id' id''
    obtain rfl := (fn0_function_l K sel).1.2 _ _ _ is' is''
    exact feq ((ps _).mp fp) ((ps _).mp gp) hl hr
  have good i f (a : Rd_entry_d i f F) := (ps _).mp (ff.output_mem_of_pairMember a)
  obtain ⟨L,lf,sol⟩ := gh_solve_response_equations Z real ff good (by
    intro i f p q x x' y y' if'
    obtain ⟨_,_,d,s,id',is',law⟩ := (fr i f).mp if'
    obtain ⟨g,gf,glaw,del⟩ := ms_prepare Z real fs clock zero zw (sf.bound_l id').2 (strats _ _ is')
    obtain rfl := feq (good _ _ if') gf law glaw
    exact del p q x x' y y')
  refine ⟨z,zero,L,fn0_of_function_l K lf,?_⟩
  intro n m s x y d mn ns mx ny nd
  obtain ⟨f,_,nf⟩ := ff.2.2 n (sel.bound_l ns).1
  obtain ⟨_,_,d',s',nd',ns',law⟩ := (fr n f).mp nf
  obtain rfl := (fn0_function_l K sf).1.2 _ _ _ nd nd'
  obtain rfl := (fn0_function_l K sel).1.2 _ _ _ ns ns'
  obtain ⟨y',_,xy⟩ := (good _ _ nf).2.2 x (lf.output_mem_of_pairMember mx)
  obtain rfl := lf.1.2 _ _ _ (sol _ _ _ _ _ mn nf mx xy) ny
  obtain ⟨_,_,u,ur,head,r,rr,h⟩ := (law _ _).mp xy
  exact ⟨u,r,ur,rr,head,h⟩

#print axioms gh_martin_simultaneous_strategies
end UltimateL.Intro.RankMarker
