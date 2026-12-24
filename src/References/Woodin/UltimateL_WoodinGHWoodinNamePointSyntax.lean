import UltimateL_WoodinGHWoodinPrefixDecoder
import UltimateL_WoodinGHWoodinWideRecovery
import UltimateL_WoodinGHLarsonFibreAtomic
import UltimateL_WoodinGHWoodinPairParameters
import UltimateL_WoodinGHMarkedGraph

/-! A uniform first-order name-reading test for the pointed Vopěnka
extension. The name is arbitrary; its support is an actual ground
set. The interpreted Boolean code need not belong to the ground. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

set_predicate GhWideNamePoint / ghWideNamePoint_m (Y w S B L C f g D τ) in M using Z,K,Z.1,J :=
  ⟪∃ t x y F v, GhPrefixDecode(S,C,Y,t) ∧ Fn0_d(w,w,x) ∧ Fn0_d(w,w,y) ∧
    GhCodePair(w,f,g,x,y,t) ∧ GhWideFilter(w,S,B,L,x,F) ∧ nv_value_sat_l(F,D,τ,v) ∧ GhWideCodeRead(w,S,v,y)⟫

noncomputable def ghWoodinNamePointFormula : Formula 1 10 :=
  ghWideNamePoint_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)

theorem gh_woodin_name_point_closed : ghWoodinNamePointFormula.FreeClosed :=
  ghWideNamePoint_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem gh_woodin_name_point_read (ρ : Env M 10) : Formula.satisfies ρ ghWoodinNamePointFormula ↔
    GhWideNamePoint Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) :=
  ghWideNamePoint_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)

theorem gh_read_on_full_image (e : FullMap N M) (ord : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {w S c x : N.Domain} (hw : N.IsOmega w) :
    GhWideCodeRead V w S c x ↔ GhWideCodeRead Z (e.map w) (e.map S) (e.map c) (e.map x) := by
  have wo := image_omega_kp_l e.map e.inj e.full V K hw
  have vl {P : Structure.{0}} (W : P.Models ZF) {o u a b : P.Domain} (r : GhWideCodeRead W o u a b) :
      GhWideCode W o u a := by
    obtain ⟨k,T,ko,fs,A,R,F,L,p,t,_⟩ := r
    exact ⟨k,T,ko,fs,A,R,F,L,p,t⟩
  exact ⟨fun r => (gh_wide_read_absolute Z V e hw wo (vl V r)).mp r,
    fun r => (gh_wide_read_absolute Z V e hw wo ((gh_wide_code_absolute Z V e hw wo ord).mpr (vl Z r))).mpr r⟩

theorem gh_wide_filter_full_image (e : FullMap N M) (ord : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {w S B L x G : N.Domain} (hw : N.IsOmega w) (filt : GhWideFilter V w S B L x G) :
    GhWideFilter Z (e.map w) (e.map S) (e.map B) (e.map L) (e.map x) (e.map G) := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP V) Z.1 e.map e.inj e.full
  intro p
  constructor
  · intro pg
    obtain ⟨q,qg,rfl⟩ := (e.full G p).mp pg
    obtain ⟨qb,c,qc,read⟩ := (filt q).mp qg
    exact ⟨e.mem.mpr qb,e.map c,(ent q c L).mp qc,(gh_read_on_full_image Z V e ord hw).mp read⟩
  · rintro ⟨pb,c,pc,read⟩
    obtain ⟨q,qb,rfl⟩ := (e.full B p).mp pb
    obtain ⟨u,v,uv,eq,rfl⟩ := pull pc
    exact e.mem.mpr ((filt q).mpr ⟨qb,v,e.inj eq ▸ uv,(gh_read_on_full_image Z V e ord hw).mpr read⟩)

include Z V in
theorem gh_name_value_image (e : FullMap N M) {F D τ x : N.Domain} (v : Nv_value_d F D τ x) :
    Nv_value_d (e.map F) (e.map D) (e.map τ) (e.map x) := by
  obtain ⟨td,R,X,A,er,ev,entry⟩ := v
  obtain ⟨er',ev'⟩ := nv_eval_image_l V Z e.map e.inj e.full er ev
  exact ⟨e.mem.mpr td,e.map R,e.map X,e.map A,er',ev',
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1 τ x A).mp entry⟩

#print axioms gh_woodin_name_point_read
#print axioms gh_wide_filter_full_image
#print axioms gh_name_value_image
end UltimateL.Intro.RankMarker
