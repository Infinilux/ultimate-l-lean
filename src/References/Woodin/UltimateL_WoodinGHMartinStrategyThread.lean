import UltimateL_WoodinGHMartinStrategyArray
import UltimateL_WoodinGHMartinGameRow

/-! Martin--Steel Claim 4. Assemble the simultaneous games into the
literal strategy codes (σ↾n)⌢x_n; both boards of game n have exactly the
same fixed prefix. Apply the actual three-clause comparison game to the
resulting real play. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R n m σ d z v u y : M.Domain} (real : Baire_d J w R)

include Z real in
/-- Moving a common-stem digit into the first move does not change
the literal full code; the two concatenations use native finite addition. -/
theorem gh_martin_paste_shift (nw : M.mem n w) (mw : M.mem m w) (mn : M.SuccessorOf m n)
    (zero : ∀ c, ¬ M.mem c z) (sf : Fn0_d w w σ) (uf : Fn0_d w w u) (yf : Fn0_d w w y)
    (nd : Rd_entry_d n d σ) (head : GhMSHead (M:=M) z d v u) (paste : GhMSPaste Z w m σ v y) :
    GhMSPaste Z w n σ u y := by
  let ow := real.1.isOrdinal K
  have zw : M.mem z w := (uf.bound_l head.1).1
  obtain ⟨t,tr,pt⟩ := gh_martin_paste_exists Z real nw sf uf
  have tf := fn0_of_function_l K ((real.2 t).mp tr)
  suffices y=t by exact this.symm ▸ pt
  apply Fn0_d.ext_l Z.1 yf tf
  intro i iw
  obtain ⟨b,_,ib⟩ := yf.2.1 i iw
  refine ⟨b,ib,(pt i iw b).mpr ?_⟩
  rcases (paste i iw b).mp ib with ⟨im,ib'⟩|⟨j,jw,add,jb⟩
  · rcases (mn i).mp im with h|h
    · exact .inl ⟨h,ib'⟩
    · obtain rfl := Z.1.eq_of_same_members i n h
      obtain rfl := (fn0_function_l K sf).1.2 _ _ _ ib' nd
      exact .inr ⟨z,zw,(ZF.ordinalAddition_zero_iff Z J zero).mpr rfl,head.1⟩
  · obtain ⟨s,sj,sw⟩ := real.1.1.2 j jw
    obtain ⟨c,_,sc⟩ := uf.2.1 s sw
    have eq := head.2 j s b c sj jb sc
    obtain ⟨i',ji,_⟩ := ZF.ordinalAddition_existsUnique Z J j (ow.mem mw)
    have ii := Structure.natural_add_comm Z J real.1 mw jw add ji
    obtain ⟨h,jh,is'⟩ := (ZF.ordinalAddition_successor_iff Z J (ow.mem nw) mn).mp (ii.symm ▸ ji)
    obtain ⟨h',nh,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ow.mem jw)
    have hh := Structure.natural_add_comm Z J real.1 jw nw jh nh
    exact .inr ⟨s,sw,(ZF.ordinalAddition_successor_iff Z J (ow.mem jw) sj).mpr ⟨h',nh,hh ▸ is'⟩,eq.symm ▸ sc⟩

variable {E O I S U B δ Q H T G P Y V N L A : M.Domain}
    (fs : Fseq_space_d J w w I) (clock : GhExactClock Z w E O)
    (ord : M.IsOrdinal δ) (op : M.IsOrdinal P) (pair : M.IsCartesianProduct J Q w δ)
    (space : Fseq_space_d J w Q H) (sf : Fn0_d w w σ) (inB : M.mem σ B)
    (dual : ∀ x, M.mem x R → (Tp_projection_d J w w Q H T x ↔ ¬ M.mem x B))
    (exhaust : ∀ i r, M.mem i w → Fn0_d i δ r →
      ∃ t, M.mem t w ∧ ∀ k, M.mem k w → M.MemberSubset t k → Rd_entry_d k r G)
    (down : ∀ k i j r u, M.mem k w → M.mem i w → M.mem j w → Fn0_d i δ r →
      Fn0_d j δ u → M.MemberSubset u r → Rd_entry_d k r G → Rd_entry_d k u G)
    (norm : Fn0_d B V Y) (typed : ∀ x y, Rd_entry_d x y Y → Fn0_d w P y)
    (tests : Fn0_d w N L)
    (refined : ∀ k X, Rd_entry_d k X L → ∀ v, M.mem v X → GhWordMeets (M:=M) P A v)

include Z real fs clock ord op pair space sf inB dual exhaust down norm typed tests refined in
/-- A sequence of genuine II winning strategies in the original comparison
games gives a single branch through all the initial tests. Neither a play
matrix nor a good norm comparison nor a branch witness is an input. -/
theorem gh_martin_winning_strategies_thread (selected : Fn0_d w U S)
    (won : ∀ n s X, Rd_entry_d n s S → Rd_entry_d n X L →
      ∃ Pay, (∀ r, M.mem r Pay ↔ M.mem r R ∧ GhMSLost Z w R B δ Q H T G P Y n X σ E O r) ∧
        Gm_win_d J false w R I Pay s) :
    ∃ b, Fn0_d w P b ∧ ∀ n X, M.mem n w → Rd_entry_d n X A →
      ∃ r, M.mem r X ∧ Fn0_d n P r ∧ M.MemberSubset r b := by
  obtain ⟨z,zero,F,ff,runs⟩ := gh_martin_simultaneous_strategies Z real fs clock sf selected (by
    intro n s ns
    obtain ⟨X,_,nX⟩ := tests.2.1 n (selected.bound_l ns).1
    obtain ⟨_,_,win⟩ := won n s X ns nX
    exact win.1)
  obtainₛ a,af,ar := ⟪n ∈ w ↦ t ∈ R | t ∈ R ∧ ∃ x, rd_entry0_sat_l(n,x,F) ∧ GhMSPaste(w,n,σ,x,t)⟫ using J
  case total =>
    intro n nw
    obtain ⟨x,xR,nx⟩ := ff.2.1 n nw
    obtain ⟨t,tR,p⟩ := gh_martin_paste_exists Z real nw sf (fn0_of_function_l K ((real.2 x).mp xR))
    exact ⟨t,tR,x,nx,p⟩
  case unique =>
    rintro n _ t t' ⟨tr,x,nx,pt⟩ ⟨tr',y,ny,pt'⟩
    obtain rfl := (fn0_function_l K ff).1.2 _ _ _ nx ny
    exact gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 t).mp tr)) (fn0_of_function_l K ((real.2 t').mp tr')) pt pt'
  have base n x (nx : Rd_entry_d n x a) : GhAgree n σ x := by
    obtain ⟨nw,xR,_,_,p⟩ := (ar _ _).mp nx
    intro i h b
    have iw := (real.1.isOrdinal K).transitive n nw i h
    have f {d} (id' : Rd_entry_d i d σ) := (p i iw d).mpr (.inl ⟨h,id'⟩)
    refine ⟨f,fun ib => ?_⟩
    obtain ⟨d,_,id'⟩ := sf.2.1 i iw
    exact ((real.2 x).mp xR).1.2 _ _ _ (f id') ib ▸ id'
  apply gh_martin_winning_runs_thread Z real ord op pair space (fn0_of_function_l K af) sf inB base dual exhaust down
    norm typed tests refined (I:=I) (E:=E) (O:=O)
  intro n m x y X mn nx my nX
  obtain ⟨nw,xR,v,nv,px⟩ := (ar _ _).mp nx
  obtain ⟨mw,yR,t,mt,py⟩ := (ar _ _).mp my
  obtain ⟨s,_,ns⟩ := selected.2.1 n nw
  obtain ⟨d,_,nd⟩ := sf.2.1 n nw
  obtain ⟨u,r,ur,rr,head,ru,rv,fol⟩ := runs n m s t v d mn ns mt nv nd
  obtain ⟨Pay,pr,win⟩ := won n s X ns nX
  exact ⟨Pay,s,r,u,v,pr,win,rr,fol,ur,(ff.bound_l nv).2,ru,rv,
    gh_martin_paste_shift Z real nw mw mn zero sf (fn0_of_function_l K ((real.2 u).mp ur))
      (fn0_of_function_l K ((real.2 y).mp yR)) nd head py,px⟩

#print axioms gh_martin_paste_shift
#print axioms gh_martin_winning_strategies_thread
end UltimateL.Intro.RankMarker
