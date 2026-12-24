import UltimateL_WoodinGHNormCompressedPower

/-! In one earlier target, retain the original successful real row and
identify the *same actual set* as the complete real powerset of the
compressed universe, of its actual microstep, and of its Jensen
predecessor. No closure claim about the entire earlier successor. -/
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

theorem gh_norm_earlier_power_row {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (Φ : Lr_family) :
    ∃ α V i X W L r E A K₀ G C F γ V' U' X' L' t' δ W',
      Ja_d S α V ∧ M.SuccessorOf β α ∧
      GhNormProperMicro Z b.w R S α V U i X [t,L] (ghNormRowQueries++(ghNormPowerQueries++Φ))
        A K₀ G C F γ V' U' X' ∧
      GhFixedHit (M:=M) U t L ∧ GhRootTape Z X b.w t L ∧ Rd_entry_d L L' F ∧
      Rd_entry_d t t' F ∧ M.mem t' X' ∧ M.IsOrdinal t' ∧ M.mem L' X' ∧ M.IsSetFunction J L' ∧
      M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ U' ∧ M.mem r R ∧ M.MemberSubset E R ∧
      GhFixedGoal (M:=M) x f g E R ∧
      (∀ Y,M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y) ∧
      (∀ s z,M.mem s R → M.mem z R → (St_d U ghNormODRealRead_m (fun j=>[z,s,t].get j) ↔
        ∃ Y,Rd_entry_d s Y L' ∧ M.mem z Y)) ∧
      (∀ z,M.mem z R → (M.mem z E ↔ ∃ Y,Rd_entry_d r Y L' ∧ M.mem z Y)) ∧
      (∀ q,M.IsOrdinal q → ¬ GhFixedHit (M:=M) U' q L') ∧
      M.mem W X ∧ (∀ Y,M.mem Y W ↔ M.mem Y U ∧ M.MemberSubset Y R) ∧
      Rd_entry_d W W' F ∧ M.mem W' X' ∧ M.MemberSubset W' V' ∧
      (∀ Y,M.mem Y W' ↔ M.mem Y C ∧ M.MemberSubset Y R) ∧
      (∀ Y,M.mem Y W' ↔ M.mem Y X' ∧ M.MemberSubset Y R) ∧
      (∀ Y,M.mem Y W' ↔ M.mem Y V' ∧ M.MemberSubset Y R) ∧
      ∀ Y,M.MemberSubset Y R → M.mem Y U' → (¬M.mem Y X' ↔ ¬M.mem Y V') := by
  obtain ⟨α,V,i,X,W,L,r,E,A,K₀,G,C,F,γ,V',U',X',L',t',δ,stage,next,m,wx,power,hit,_,tape,ll,tt,
      lx',tx',ot',fn',succ,db,older,rr,er,yes,least,rows,read,no⟩ :=
    gh_norm_earlier_function Z bs dc idx xr sel (ghNormPowerQueries++Φ)
  obtain ⟨a,v,j,asuc,agree⟩ := gh_norm_selected_no_new_real_sets Z bs dc idx xr sel
  have ae := asuc.predecessor_eq Z.1 j.1 next
  subst a
  have ve := ja_value_unique_l S K₁ j.2 stage.2
  subst v
  have wv : M.MemberSubset W V := fun y yw=>(agree y ((power y).mp yw).2).mp ((power y).mp yw).1
  have ss := sel.genuine.seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := sel.genuine.seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tu := ja_transitive_l S K₁ ss sel.genuine.level.2
  obtain ⟨W',map,small,sub,exactC,exactV⟩ := gh_norm_compressed_power Z m
    (fun _ h=>List.mem_append_right _ (List.mem_append_left _ h)) ss rs tu wx power wv
  obtain ⟨_,_,_,tower,edge⟩ := m.micro
  have transX := (tower.inside i X' edge).2
  have exactX y : M.mem y W' ↔ M.mem y X' ∧ M.MemberSubset y R :=
    ⟨fun h=>⟨transX W' small y h,((exactC y).mp h).2⟩,
     fun h=>(exactC y).mpr ⟨m.collapse.transit X' (m.collapse.copy.function.bound_l m.micro_image).2 y h.1,h.2⟩⟩
  exact ⟨α,V,i,X,W,L,r,E,A,K₀,G,C,F,γ,V',U',X',L',t',δ,W',stage,next,m,hit,tape,ll,tt,tx',ot',lx',
    fn',succ,db,older,rr,er,yes,least,rows,read,no,wx,power,map,small,sub,exactC,exactX,exactV,
    fun y yr _=>not_congr (((and_iff_left yr).symm.trans (exactX y).symm).trans ((exactV y).trans (and_iff_left yr)))⟩

#print axioms gh_norm_earlier_power_row
end UltimateL.Intro.RankMarker
