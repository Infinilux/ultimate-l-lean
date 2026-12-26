import ColumnVpPrikryMasterTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_master_generic_meets {w F X U A T o P L p₀ : M.Domain} {G : M.Domain→Prop}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F)
    (_O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (master : PrikryMasterTree (M:=M) F A T)
    (_mt : MathiasTree Z w F X U o T) (p0 : KPair_d M p₀ o T) (pg : G p₀)
    (tree : ∀s V,Rd_entry_d s V A→MathiasTree Z w F X U s V) :
    ∀p s C,G p→KPair_d M p s C→∀V,Rd_entry_d s V A→∀q,KPair_d M q s V→G q := by
  intro p s C pG ps V sV q qs
  obtain ⟨s',C',ps',ct⟩ := (pc p).mp (gen.proper p pG).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
  obtain ⟨r,rg,rp,r0⟩ := gen.directed p p₀ pG pg
  obtain ⟨u,B,ru,bt⟩ := (pc r).mp (gen.proper r rg).1
  obtain ⟨_,_,u',B',s',C',ru',ps',su,bc⟩ := (order r p).mp rp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ru ru'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
  obtain ⟨_,_,u',B',o',T',ru',p0',ou,bT⟩ := (order r p₀).mp r0
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ru ru'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M p0 p0'
  have vt := tree s V sV
  have bv : M.MemberSubset B V := by
    intro v vb
    obtain ⟨vf,cmp⟩ := bt.2.2.1 v vb
    have vv (sv : M.MemberSubset s v) : M.mem v V :=
      ((master v).mp (bT v vb)).2 s vt.1 sv V sV
    rcases cmp with vu|uv
    · rcases word_prefix_comparable Z hw space vf vt.1 bt.1 vu su with vs|sv
      · exact vt.2.2.2.1 s vt.2.1 v vf vs
      · exact vv sv
    · exact vv (fun x xs=>uv x (su x xs))
  have qp := (pc q).mpr ⟨s,V,qs,vt⟩
  have rq := (order r q).mpr ⟨(gen.proper r rg).1,qp,u,B,s,V,ru,qs,su,bv⟩
  exact gen.upward r q rg qp rq

#print axioms prikry_master_generic_meets
end UltimateL.RouteCol
