import UltimateL_WoodinGHLarsonMeasureRestriction

/-! The original ordinal can be used literally after restriction to a
large domain. The graph that assigns a restricted representative its
address is independent of the choice of its extension. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhVarPaddingEq / ghVarPaddingEq_m (a z) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,z)⟫

include Z in
theorem gh_var_address_pad {D B κ z g : M.Domain} (bd : M.MemberSubset B D)
    (zk : M.mem z κ) (gf : Fn0_d B κ g) :
    ∃ f, Fn0_d D κ f ∧ M.IsRestrictionOf J g f B := by
  obtainₛ (point) f,ff,read := ⟪d ∈ D ↦ x ∈ κ |
    (d ∈ B ∧ rd_entry0_sat_l(d,x,g)) ∨ (d ∉ B ∧ GhVarPaddingEq(x,z))⟫ using J
  case value =>
    intro d _
    by_cases db : M.mem d B
    · obtain ⟨x,xk,dx⟩ := gf.2.1 d db
      exact ⟨x,xk,.inl ⟨db,dx⟩,fun y h =>
        (fn0_function_l K gf).1.2 d x y dx (h.resolve_right (fun t => t.1 db)).2⟩
    · exact ⟨z,zk,.inr ⟨db,rfl⟩,fun _ h => (h.resolve_left (fun t => db t.1)).2.symm⟩
  refine ⟨f,fn0_of_function_l K ff,(fn0_function_l K gf).1.1,fun d x => ⟨?_,?_⟩⟩
  · intro dg
    have db := (gf.bound_l dg).1
    exact ⟨db,(read d x).mpr ⟨bd d db,.inl ⟨db,dg⟩⟩⟩
  · rintro ⟨db,df⟩
    exact ((((read d x).mp df).2).resolve_right (fun h => h.1 db)).2

set_predicate GhVarPaddedAddress / ghVarPaddedAddress_m (B q g a) in M using J, Z.1 :=
  ⟪∃ f, rd_entry0_sat_l(f,a,q) ∧ Formula.satisfies_isRestriction_iff(g,f,B)⟫

/-- The trace quotient has the original ordinal δ, with the same
address for every representative and its restriction. -/
theorem gh_var_addresses_on_large {w D U W V κ z H δ q B : M.Domain}
    (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (cc : FilterZF.Cc_d w D U) (bu : M.mem B U)
    (bf : GhVarAddressBound (M:=M) D W V κ z)
    (family : ∀ f, M.mem f H ↔ Fn0_d D κ f ∧ GhVarAddressLarge (M:=M) U V f)
    (addr : GhVarOrdinalAddress Z D U κ H δ q) :
    ∃ U' V' H' q',
      GhVarFilterTrace (M:=M) B U U' ∧ FilterZF.Maximal_d (ℳ:=M) B U' ∧ FilterZF.Cc_d w B U' ∧
      M.IsRestrictionOf J V' V B ∧ GhVarAddressBound (M:=M) B W V' κ z ∧
      (∀ g, M.mem g H' ↔ Fn0_d B κ g ∧ GhVarAddressLarge (M:=M) U' V' g) ∧
      GhVarOrdinalAddress Z B U' κ H' δ q' ∧
      (∀ g a, Rd_entry_d g a q' ↔ M.mem g H' ∧ GhVarPaddedAddress Z B q g a) := by
  let base := ultra.1.base_l
  have bd := base.bounds B bu
  obtain ⟨U',trace,ultra',cc'⟩ := gh_var_restrict_ultra Z hw ultra cc bu
  obtain ⟨V',vr⟩ := ZF.exists_restriction Z J V B
  have newBound : GhVarAddressBound (M:=M) B W V' κ z := ⟨
    fn0_of_function_l K (vr.isSetFunctionFromTo (fn0_function_l K bf.functions) bd),bf.zeroBound,
    fun d Y dy => bf.bound d Y ((vr.2 d Y).mp dy).2,
    fun d Y dy => bf.containsZero d Y ((vr.2 d Y).mp dy).2⟩
  obtain ⟨_,H',_,hf⟩ := gh_var_address_families Z B U' V' κ
  obtainₛ (point) q',qf,read := ⟪g ∈ H' ↦ a ∈ δ | GhVarPaddedAddress(B,q,g,a)⟫ using J
  case value =>
    intro g gh
    obtain ⟨gg,gs⟩ := (hf g).mp gh
    obtain ⟨f,ff,fr⟩ := gh_var_address_pad Z bd bf.zeroBound gg
    have fs := (gh_var_supported_restrict Z base bu trace vr fr).mpr gs
    obtain ⟨a,ad,fa⟩ := addr.function.2.2 f ((family f).mpr ⟨ff,fs⟩)
    refine ⟨a,ad,⟨f,fa,fr⟩,?_⟩
    rintro b ⟨f',fb,fr'⟩
    have eq := ((gh_var_comparisons_restrict Z base bu trace (κ:=κ) fr fr').1).mpr
      (rp_eq_refl_l ultra'.1.base_l gg)
    exact ((addr.read f f' a b fa fb).1).mpr eq
  refine ⟨U',V',H',q',trace,ultra',cc',vr,newBound,hf,⟨addr.ordinal,qf,?_,?_⟩,read⟩
  · intro a ad
    obtain ⟨f,fh,fa⟩ := addr.onto a ad
    obtain ⟨ff,fs⟩ := (family f).mp fh
    obtain ⟨g,fr⟩ := ZF.exists_restriction Z J f B
    have gf := fn0_of_function_l K (fr.isSetFunctionFromTo (fn0_function_l K ff) bd)
    have gh := (hf g).mpr ⟨gf,(gh_var_supported_restrict Z base bu trace vr fr).mp fs⟩
    exact ⟨g,gh,(read g a).mpr ⟨gh,f,fa,fr⟩⟩
  · intro g h a b ga hb
    obtain ⟨_,f,fa,gr⟩ := (read g a).mp ga
    obtain ⟨_,f',fb,hr⟩ := (read h b).mp hb
    have cmp := gh_var_comparisons_restrict Z base bu trace (κ:=κ) gr hr
    exact ⟨((addr.read f f' a b fa fb).1).trans cmp.1,((addr.read f f' a b fa fb).2).trans cmp.2⟩

set_predicate GhVarAddressPair / ghVarAddressPair_m (p q a b) in M :=
  ⟪∃ f, rd_entry0_sat_l(f,a,p) ∧ rd_entry0_sat_l(f,b,q)⟫

/-- Any other independently collapsed address map for the trace is
order-isomorphic to the transported one, via the actual same-representative
graph. -/
theorem gh_var_address_order_iso {D U κ H α β p q : M.Domain}
    (left : GhVarOrdinalAddress Z D U κ H α p)
    (right : GhVarOrdinalAddress Z D U κ H β q) :
    ∃ T, M.IsSetBijectionFromTo J T α β ∧
      (∀ a b, Rd_entry_d a b T ↔ M.mem a α ∧ GhVarAddressPair (M:=M) p q a b) ∧
      ∀ a b c d, Rd_entry_d a c T → Rd_entry_d b d T → (M.mem a b ↔ M.mem c d) := by
  obtainₛ (point) T,tf,read := ⟪a ∈ α ↦ b ∈ β | GhVarAddressPair(p,q,a,b)⟫ using J
  case value =>
    intro a aa
    obtain ⟨f,fh,fa⟩ := left.onto a aa
    obtain ⟨b,bb,fb⟩ := right.function.2.2 f fh
    refine ⟨b,bb,⟨f,fa,fb⟩,?_⟩
    rintro c ⟨g,ga,gc⟩
    exact (right.read f g b c fb gc).1.mpr ((left.read f g a a fa ga).1.mp rfl)
  refine ⟨T,⟨⟨tf,?_⟩,?_⟩,read,?_⟩
  · intro a b c ac bc
    obtain ⟨_,f,fa,fc⟩ := (read a c).mp ac
    obtain ⟨_,g,gb,gc⟩ := (read b c).mp bc
    exact (left.read f g a b fa gb).1.mpr ((right.read f g c c fc gc).1.mp rfl)
  · intro b bb
    obtain ⟨f,fh,fb⟩ := right.onto b bb
    obtain ⟨a,aa,fa⟩ := left.function.2.2 f fh
    exact ⟨a,aa,(read a b).mpr ⟨aa,f,fa,fb⟩⟩
  · intro a b c d ac bd
    obtain ⟨_,f,fa,fc⟩ := (read a c).mp ac
    obtain ⟨_,g,gb,gd⟩ := (read b d).mp bd
    exact ((left.read f g a b fa gb).2).trans ((right.read f g c d fc gd).2).symm

private set_predicate GhVarOrdinalMoved / ghVarOrdinalMoved_m (T a) in M :=
  ⟪∃ b, rd_entry0_sat_l(a,b,T) ∧ ¬ GhVarPaddingEq(a,b)⟫

theorem gh_var_ordinal_iso_identity {α β T : M.Domain} (ao : M.IsOrdinal α) (bo : M.IsOrdinal β)
    (bij : M.IsSetBijectionFromTo J T α β)
    (read : ∀ a b c d, Rd_entry_d a c T → Rd_entry_d b d T → (M.mem a b ↔ M.mem c d)) :
    α = β ∧ ∀ a b, Rd_entry_d a b T → a = b := by
  have fix : ∀ a b, Rd_entry_d a b T → a = b := by
    intro a b ab
    apply Classical.byContradiction
    intro ne
    obtainₛ C,cut := ⟪a ∈ α | GhVarOrdinalMoved(T,a)⟫
    obtain ⟨i,ic,first⟩ := ao.least_eq_l Z.1 (fun x xc => ((cut x).mp xc).1)
      ⟨a,(cut a).mpr ⟨bij.1.1.input_mem_of_pairMember ab,b,ab,ne⟩⟩
    obtain ⟨ia,j,ij,nj⟩ := (cut i).mp ic
    have low c d (ci : M.mem c i) (cd : Rd_entry_d c d T) : c = d := by
      apply Classical.byContradiction
      intro nd
      rcases first c ((cut c).mpr ⟨ao.transitive i ia c ci,d,cd,nd⟩) with eq|lt
      · exact KP.mem_irrefl_d K i (eq ▸ ci)
      · exact KP.mem_irrefl_d K i ((ao.mem ia).transitive c ci i lt)
    apply nj
    apply Z.1.eq_of_same_members i j
    intro c
    constructor
    · intro ci
      obtain ⟨d,_,cd⟩ := bij.1.1.2.2 c (ao.transitive i ia c ci)
      exact (low c d ci cd).symm ▸ (read c i d j cd ij).mp ci
    · intro cj
      obtain ⟨d,_,dc⟩ := bij.2 c (bo.transitive j (bij.1.1.output_mem_of_pairMember ij) c cj)
      have di := (read d i c j dc ij).mpr cj
      exact low d c di dc ▸ di
  refine ⟨Z.1.eq_of_same_members α β (fun a => ⟨?_,?_⟩),fix⟩
  · intro aa
    obtain ⟨b,bb,ab⟩ := bij.1.1.2.2 a aa
    exact (fix a b ab).symm ▸ bb
  · intro aa
    obtain ⟨b,bb,ba⟩ := bij.2 a aa
    exact fix b a ba ▸ bb

theorem gh_var_address_type_unique {D U κ H α β p q : M.Domain}
    (left : GhVarOrdinalAddress Z D U κ H α p) (right : GhVarOrdinalAddress Z D U κ H β q) :
    α = β := by
  obtain ⟨T,bij,_,read⟩ := gh_var_address_order_iso Z left right
  exact (gh_var_ordinal_iso_identity Z left.ordinal right.ordinal bij read).1

#print axioms gh_var_address_pad
#print axioms gh_var_addresses_on_large
#print axioms gh_var_address_order_iso
#print axioms gh_var_ordinal_iso_identity
#print axioms gh_var_address_type_unique
end UltimateL.Intro.RankMarker
