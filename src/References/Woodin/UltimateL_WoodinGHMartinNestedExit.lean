import UltimateL_WoodinGHMartinChildShift
import UltimateL_WoodinGHMartinRealRouting

/-! Claim 3. Apply h_u to the actual first unused input digit. In the
enlarged neighbourhood the new real still exits right there. Equality of
the child alphabets preserves the real; otherwise its true first word
strictly increases, with every later digit and every witness ordinal
untouched. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The actual finite neighbourhood selected by the first k history
numbers is finite internally, without any cardinal arithmetic or choice. -/
theorem gh_martin_numbered_domain {w I e k : M.Domain} (kw : M.mem k w)
    (idx : Fseq_space_d J w w I) (addr : M.IsSetInjectionFromTo J e I w) :
    ∃ D, Finite_d J w D ∧ (∀ s, M.mem s D ↔ M.mem s I ∧ ∃ j, M.mem j k ∧ Rd_entry_d s j e) ∧
      ∀ s, M.mem s D → ∃ n, M.mem n w ∧ Fn0_d n w s := by
  obtainₛ D,dr := ⟪s ∈ I | ∃ j ∈ k, rd_entry0_sat_l(s,j,e)⟫
  obtainₛ f,ff,fr := ⟪s ∈ D ↦ j ∈ k | j ∈ k ∧ rd_entry0_sat_l(s,j,e)⟫ using J
  case unique => exact fun _ _ _ _ h g => addr.1.1.2 _ _ _ h.2 g.2
  refine ⟨D,⟨k,kw,f,ff,fun s t j sj tj => addr.2 _ _ _ ((fr _ _).mp sj).2.2 ((fr _ _).mp tj).2.2⟩,dr,?_⟩
  intro s sd
  obtain ⟨n,nw,f⟩ := (idx s).mp ((dr s).mp sd).1
  exact ⟨n,nw,fn0_of_function_l K f⟩

variable {w D D' x k t s c a C C' h : M.Domain} (hw : M.IsOmega w) (dd : M.MemberSubset D D')
    (ex : GhMartinFirstExit (M:=M) w D x k t s c a) (xf : Fn0_d w w x)
    (src : GhMartinChildAlphabet (M:=M) w D k t s C) (dst : GhMartinChildAlphabet (M:=M) w D' k t s C')
    (shift : GhMSChildShift Z C C' h)

include Z hw dd ex xf src dst shift in
theorem gh_martin_nested_exit :
    ∃ y v d, Fn0_d w w y ∧ Rd_entry_d a d h ∧ GhMartinChange (M:=M) w k d x y ∧
      GhMartinFirstExit (M:=M) w D' y k t s v d ∧
      (C=C' → x=y) ∧ (C≠C' → M.mem a d) := by
  have ac := ex.allowed Z xf src
  obtain ⟨d,dc,ad⟩ := shift.bijection.1.1.2.2 a ac
  have old_d : M.mem d C := (src d).mpr ⟨((dst d).mp dc).1,fun ⟨t,td,pr⟩ => ((dst d).mp dc).2 ⟨t,dd t td,pr⟩⟩
  obtain ⟨y,v,yf,new,chg⟩ := ex.reroute Z hw xf src old_d
  have sy := (ds_restrict_iff_l J (fn0_function_l K new.previous) (fn0_function_l K yf).1).mpr new.previous_prefix
  have vy := (ds_restrict_iff_l J (fn0_function_l K new.child) (fn0_function_l K yf).1).mpr new.child_prefix
  have sv := ds_prefix_mono_l J (fn0_function_l K new.previous) (fn0_function_l K new.child).1 sy vy
    (fun i hi => (new.successor i).mpr (.inl hi))
  refine ⟨y,v,d,yf,ad,chg,⟨new.kw,new.tw,new.successor,new.previous,new.previous_prefix,dd s new.previous_fixed,
    new.child,new.child_prefix,fun vd => ((dst d).mp dc).2 ⟨v,vd,new.child,sv,new.digit⟩,
    new.digit,fun j p jt pf py => dd p (new.earlier j p jt pf py)⟩,?_,fun ne => shift.strict ne _ _ ad⟩
  intro eq
  obtain rfl := shift.fixed eq a d ad
  obtain ⟨b,bcode,bc⟩ := ex.digit
  have ka : Rd_entry_d k a x := ⟨b,bcode,ex.child_prefix b bc⟩
  apply Fn0_d.ext_l Z.1 xf yf
  intro i iw
  by_cases ik : i=k
  · subst i
    exact ⟨a,ka,(chg k a).mpr ⟨iw,.inl ⟨rfl,rfl⟩⟩⟩
  · obtain ⟨v,_,iv⟩ := xf.2.1 i iw
    exact ⟨v,iv,(chg i v).mpr ⟨iw,.inr ⟨ik,iv⟩⟩⟩

include Z in
/-- If the old witness input cut agrees with its opponent through the
old exit, and the true alphabet shrank, then the larger game's cut
strictly wins at this same input digit. The ordinal witnesses need agree
only before that digit. Both cuts can have different lengths. -/
theorem gh_martin_nested_strict {w k t t' n m old y d x x' a P f g : M.Domain}
    (hw : M.IsOmega w) (kw : M.mem k w) (kt : M.mem k t) (kt' : M.mem k t')
    (ok : Rd_entry_d k a old) (ad : M.mem a d)
    (chg : GhMartinChange (M:=M) w k d old y)
    (src : GhAgree n old x) (dst : GhAgree m y x')
    (kn : M.mem k n) (km : M.mem k m) (on' : M.IsOrdinal n) (om : M.IsOrdinal m)
    (ff : Fn0_d t P f) (gf : Fn0_d t' P g) (ordAgree : GhAgree k f g) :
    GhMSPairStrict (M:=M) w x f x' g := by
  obtain ⟨b,_,kb⟩ := ff.2.1 k kt
  obtain ⟨b',_,kb'⟩ := gf.2.1 k kt'
  refine ⟨k,kw,?_,ordAgree,a,b,d,b',(src k kn a).mp ok,kb,
    (dst k km d).mp ((chg k d).mpr ⟨kw,.inl ⟨rfl,rfl⟩⟩),kb',.inl ad⟩
  intro i ik v
  have ne : i ≠ k := fun eq => KP.mem_irrefl_d K k (eq ▸ ik)
  refine (src i (on'.transitive k kn i ik) v).symm.trans (Iff.trans ?_ (dst i (om.transitive k km i ik) v))
  have oldw := hw.transitive K k kw i ik
  exact ⟨fun iv => (chg i v).mpr ⟨oldw,.inr ⟨ne,iv⟩⟩,
    fun iv => ((((chg i v).mp iv).2).resolve_left (fun h => ne h.1)).2⟩

#print axioms gh_martin_numbered_domain
#print axioms gh_martin_nested_exit
#print axioms gh_martin_nested_strict
end UltimateL.Intro.RankMarker
