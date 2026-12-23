import UltimateL_WoodinGHDelayedStrategy
/-! Direct public bridge from an actual II strategy to its native
nonexpansive response graph in the authors' alternating game. -/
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
private theorem ms_response_even_lt {i p a b : M.Domain} (ia : Rd_entry_d i a E)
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
theorem gh_martin_second_causal {S x x' y y' p : M.Domain} (fn : M.IsSetFunctionFromTo J S I w)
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
    · obtain ⟨v,iv,vd⟩ := (rx'.2 i d).mp (near i ((ms_response_even_lt Z real clock ij pn).mp jn)
        d ((rx.2 i d).mpr ⟨j,ij,jd⟩))
      exact (t.left.1.1.2 _ _ _ iv ij) ▸ vd
    · exact (t.odd i j ij turn).elim)
  intro i ip d id'
  obtain ⟨j,ij,jd⟩ := (ry.2 i d).mp id'
  obtain ⟨c,cw,ic⟩ := t.left.1.2.2 i (ow.transitive p pw i ip)
  obtain ⟨c',_,add,sj⟩ := clock.right_read i j ij
  obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z J i (ow.mem (t.left.1.input_mem_of_pairMember ic))
  obtain rfl : c'=c := (unique _ add).trans (unique _ (clock.left_read _ _ ic)).symm
  have cn := (ms_response_even_lt Z real clock ic pn).mpr ip
  have jn : M.mem j n := by
    have o := ow.mem nw
    rcases ow.compare_eq_l Z.1 (t.right.1.output_mem_of_pairMember ij) nw with eq|lt|gt
    · exact (t.odd i j ij (eq.symm ▸ t.even p n pn)).elim
    · exact lt
    · rcases (sj n).mp gt with nc|nc
      · exact (KP.mem_irrefl_d K n (o.transitive _ cn n nc)).elim
      · exact (KP.mem_irrefl_d K n ((Z.1.eq_of_same_members n _ nc).symm ▸ cn)).elim
  exact (ry'.2 i d).mpr ⟨j,ij,matchprefix j jn d jd⟩

include Z real fs clock in
theorem gh_martin_second_response_graph {s : M.Domain} (sf : M.IsSetFunctionFromTo J s I w) :
    ∃ f, Fn0_d R R f ∧
      (∀ x y, Rd_entry_d x y f ↔ M.mem x R ∧ M.mem y R ∧ Response Z false w R E O s x y) ∧
      ∀ n x x' y y', M.mem n w → Rd_entry_d x y f → Rd_entry_d x' y' f →
        Initial (M:=M) n x x' → Initial (M:=M) n y y' := by
  let t := clock.turns
  obtain ⟨f,fn,graph⟩ := winning_response_map Z false real fs t.left.1 t.right.1 t.lowL t.even
    (fun j jw turn => by
      obtain ⟨i,_,p|p⟩ := t.cover j jw
      · exact ⟨i,p⟩
      · exact (t.odd i j p turn).elim) sf (fun x xr => by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩)
  exact ⟨f,fn.1,graph,fun n x x' y y' nw xy x'y' =>
    gh_martin_second_causal Z real clock sf nw ((graph x y).mp xy).2.2 ((graph x' y').mp x'y').2.2⟩

#print axioms gh_martin_second_causal
#print axioms gh_martin_second_response_graph
end UltimateL.Intro.RankMarker
