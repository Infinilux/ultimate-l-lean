import UltimateL_WoodinGHNormRealJumpFamily
import UltimateL_WoodinGHNormAnchoredPassingMinimum

/-! The actual least high passing microstep yields, inside its own
successor, an exact universal family for its predecessor's real sets
and a literal globally least successful section. It remains necessary
to supply a genuine ordinary Suslin tree for this or another family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1900000
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem gh_norm_anchored_jump_family {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ r E γ V δ W i T C q L G D u,
      M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ W ∧ GhNormHighIndex (M:=M) γ ∧
      GhNormPassingMicro Z b.w R S γ V W i T C q L r E ∧ M.mem E V ∧
      M.mem G W ∧ M.IsSetFunctionFromTo J G R C ∧ M.IsSetSurjectiveOnto J G R C ∧
      M.mem D W ∧ M.MemberSubset D R ∧ ¬M.mem D V ∧
      (∀Y,(M.mem Y V ∧ M.MemberSubset Y R) ↔ ∃a,M.mem a R ∧ GhNormFamilyRow (M:=M) b.w R f g D a Y) ∧
      (∀Y,M.mem Y V → M.MemberSubset Y R → Reduces (M:=M) b.w R Y D ∧ ¬GhSignedReducible Z R b.T D Y) ∧
      GhNormKeep Z b.w R b.T x f g D u E ∧ GhNormFamilyCoinitial Z b.w R b.T x f g D := by
  obtain ⟨r,E,γ,V,δ,W,i,T,C,q,L,D₀,_,er,goal,least,succ,db,jw,high,ev',m,_,dw,dr,fresh,_⟩ :=
    gh_norm_anchored_passing_minimum Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have ss := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tv := ja_transitive_l S K₁ ss m.predecessor.2
  have au := ja_ordinal_subset_l K₁ ss jw.1 jw.2 γ succ.predecessor_mem
  obtain ⟨e,empty⟩ := KP.exists_empty K
  obtain ⟨S₀,js⟩ := ja_value_exists_l S K₁ e
  rw [ja_zero_l S K₁ empty js] at js
  have su := ja_mem_l S K₁ (jw.1.empty_mem_of_nonempty K ⟨γ,succ.predecessor_mem⟩ empty) js jw.2
  obtain ⟨FS,fsw,fs⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite sel.genuine.generatorSubset
    sel.genuine.downset seed tv m.successor su
  have nz : ∃j,M.mem j γ := by obtain ⟨j,jg,_⟩ := high;exact ⟨j,jg⟩
  obtain ⟨C',G,_,old,gw,fn,onto⟩ := gh_norm_native_real_jump Z bs.reals idx ss m.predecessor m.successor
    nz rs su au fsw fs dw dr fresh
  have eqC : C'=C := Z.1.eq_of_same_members _ _ (fun Y=>(old Y).trans (m.power_base Y).symm)
  subst C'
  obtain ⟨_,_,_,tower,ix⟩ := m.micro
  have cw := (ja_transitive_l S K₁ ss jw.2) T (tower.inside i T ix).1 C m.power_in
  obtain ⟨D,dw',dr',dv,rows,all,strict⟩ := gh_norm_real_jump_family Z bs.reals idx bs.finite ss
    m.predecessor m.successor nz rs cw old gw fn onto
  obtain ⟨u,ur,ue⟩ := onto E ((old E).mpr ⟨ev',er⟩)
  have pass := rows u E ue
  exact ⟨r,E,γ,V,δ,W,i,T,C,q,L,G,D,u,succ,db,jw,high,m,ev',gw,fn,onto,dw',dr',dv,all,strict,
    ⟨ur,pass,goal,least⟩,fun F fr fg=>⟨u,E,ur,pass,goal,least F fr fg⟩⟩

#print axioms gh_norm_anchored_jump_family
end UltimateL.Intro.RankMarker
