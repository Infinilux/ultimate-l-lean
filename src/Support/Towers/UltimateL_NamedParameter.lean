import UltimateL_NamedHeight
import UltimateL_NamedStart
import UltimateL_LowNamed
import UltimateL_CaptureProjected
import UltimateL_CaptureNamedLift
import UltimateL_PrelimNamedUpsilon
import UltimateL_PrelimNamedLabels
import UltimateL_NamedDecode
import UltimateL_ParameterStart

/-!
# Sections 2.12–2.17 for the internal side orders

This version does not require well-foundedness of the ground relation
or standardness of its natural numbers. The target rank's satisfaction of
ZFC is needed only for the chosen cut, not for every elementary rank.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace

universe u
variable {D : Structure.{u}}
variable {a : Parameters D} (C : D.Models ZFC) {P R : D.Domain} {K : D.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Ext" => extension_l D (ZFC.models_zf_l C) P R P K


theorem section_two_internal {W₀ : D.Domain} (A : a.Data I)
    (sc : Intro.SupercompactAt I a.delta)
    (reflect : ∀ na : Nonempty {x // D.mem x a.thetaRank},
      (rt_model_l a.thetaRank na).Models ZFC)
    (up : a.Upper I W₀ P R) (gen : Generic_d D P R P K) :
    Nonempty (NamedAlignment C a P R K) := by
  have strong := (inaccessible C sc).2.1
  obtain ⟨e,U,Y,B,π,σ,d,ω₁,old,h,card,_,htc,htf,rank⟩ :=
    lemma_2_14_internal C A strong up gen
  let nb : Nonempty {x // (Ext).mem x B} := ⟨⟨d,h.named_delta.1⟩⟩
  let na : Nonempty {x // D.mem x a.thetaRank} := ⟨⟨a.delta,h.named_delta.2⟩⟩
  obtain ⟨j,pe,graph,coords,range⟩ := h.inverse_embedding nb na
  let δ : (rt_model_l B nb).Domain := ⟨d,h.named_delta.1⟩
  have cut : (j δ).val = a.delta := h.inverse_cut nb na graph

  have c := models_of_embedding pe
    (rt_model_ext_l (preserves_zf_l up.order Z gen).1 h.collapse.transitive nb)
    (reflect na)
  have n := ZFC.models_zf_l (reflect na)
  obtain ⟨p,jp⟩ := upper_preimage C nb na A.toRankData up gen range a.tower
    (by simp [Parameters.lowNames])
  obtain ⟨ω,v,r,jw,jv,tower,g⟩ :=
    lemma_2_15_from_supercompact C na pe c n sc A up gen range jp cut
  obtain ⟨T,Q,S,H,lower,proj,hg⟩ := projected_exists_internal C A up gen
  obtain ⟨κ,m,f,κval,collapseκ,im,fm,gm,if',ff,gf,aligned⟩ :=
    h.graph_upsilon_native C nb na pe graph range c A strong up gen old lower proj hg jp cut
      tower g htf (fun eq => Seed.named_coded_of_label C na pe (ZF.modelsKP n) range up gen cut
        A (fun _ _ hx xp => lemma_2_12_internal C A strong up hx xp)
        (MeasureStep.internal_can_label C A sc up eq))
  have initial : ∀ X, K X → Captures D X a.p → ∃ b, (j b).val = a.p ∧
      Induced (rt_model_l B nb) (rt_model_l a.thetaRank na) j p b := by
    intro X kx cap
    have hx := up.sound Z (gen.proper X kx).1
    have px := hx.2.1 _ (show a.p ∈ a.highNames by simp [Parameters.highNames])
    obtain ⟨hv,U',_,un,_⟩ := A.towerData.carrier.refines.valid _ A.condition
    obtain ⟨inU,capt⟩ := stable_capture_named C A.toRankData up gen kx hv
      ((captures_iff un).mpr ⟨px,cap⟩)
    let q : (rt_model_l a.thetaRank na).Domain := ⟨a.p,v_transitive_l I A.middleRank _
      (show D.mem a.tower a.thetaRank from jp ▸ (j p).property) _ A.condition⟩
    obtain ⟨b,eq⟩ := (range q).mpr inU
    have jb : (j b).val = a.p := congrArg Subtype.val eq
    have bp := (mem_iff pe b p).mpr
      (show D.mem (j b).val (j p).val from by rw [jb,jp];exact A.condition)
    exact ⟨b,jb,ground_seed C na pe c A.toRankData range bp (by rw [jb];exact capt)⟩
  exact ⟨⟨e,U,Y,B,π,σ,d,ω₁,old,h,card,htc,htf,rank,nb,na,j,pe,graph,coords,range,c,
    p,r,v,ω,δ,jp,cut,rfl,jw,jv,tower,g,initial,
    T,Q,S,H,lower,proj,hg,κ,m,f,κval,collapseκ,im,fm,gm,if',ff,gf,aligned⟩⟩

variable {W : D.Domain}

theorem start_with_parameter_internal (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (A : a.Data I)
    (sc : Intro.SupercompactAt I a.delta)
    (reflect : ∀ na : Nonempty {x // D.mem x a.thetaRank},
      (rt_model_l a.thetaRank na).Models ZFC)
    (upper : a.Upper I W P R)
    {n : Nat} (v : Fin n → D.Domain) (tv : ∀ i, D.mem (v i) a.low) :
    ∃ K, ∃ s : NamedStart C a P R K, ∃ t : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
      ∀ i, (s.z.j (t i)).val = v i := by

  have strong := (inaccessible C sc).2.1
  obtain ⟨K,gen,X,kx,cap,tx⟩ := named_initial_generic C enum onto A strong upper v
    (fun i => A.low_sub Z _ (tv i))
  obtain ⟨z⟩ := section_two_internal C A sc reflect upper gen
  obtain ⟨b,hb,gb⟩ := z.initial X kx cap
  have pre := upper_preimage C z.nb z.na A.toRankData upper gen z.range
  obtain ⟨f,jf⟩ := pre a.f (by simp [Parameters.lowNames])
  obtain ⟨κ,jκ⟩ := pre a.kappa (by simp [Parameters.lowNames])
  obtain ⟨lam,jlam⟩ := pre a.lam (by simp [Parameters.lowNames])
  have tr := v_transitive_l I A.middleRank _ (ZF.v_mem_l I Z A.lowRank A.middleRank A.thetaAbove)
  have exists_t (i : Fin n) : ∃ t, (z.j t).val = v i := by
    obtain ⟨t,eq⟩ := (z.range ⟨v i,tr _ (tv i)⟩).mpr ⟨X,kx,tx i⟩
    exact ⟨t,congrArg Subtype.val eq⟩
  exact ⟨K,⟨z,W,upper,gen,⟨X,kx,cap⟩,b,hb,gb,f,jf,κ,jκ,lam,jlam⟩,Classical.axiomOfChoice exists_t⟩

variable {k : Kind} {ω κ δ μ θ V p f B : D.Domain} {n : Nat}

/-- Use the precise supplied μ and θ, rather than replacing the
reflected cuts by arbitrary inaccessible cardinals. -/
theorem parameter_at_cuts_internal (enum : Nat → D.Domain)
    (onto : Function.Surjective enum)
    (sc : Intro.SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (cond : D.mem p P) (dm : D.mem δ μ) (base : V_d I μ B) (ki : D.mem κ B)
    (fi : D.mem f B) (v : Fin n → D.Domain) (tv : ∀ i, D.mem (v i) B) (lt : D.mem μ θ) (reg : D.IsRegularCardinal I θ)
    (strong : D.IsStrongLimitCardinal I θ) :
    ∃ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      D.IsStrongLimitCardinal I a.theta ∧
      ∃ L Q S T J O, a.Realized I L Q S T J O ∧
        ∃ K, ∃ s : NamedStart C a J O K, ∃ t : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
          ∀ i, (s.z.j (t i)).val = v i := by
  obtain ⟨a,spec,st,_,L,Q,S,T,J,O,real⟩ :=
    realize_at_inaccessible C sc tower cond dm base ki fi lt reg strong
  refine ⟨a,spec,st,L,Q,S,T,J,O,real,?_⟩
  have sc' : Intro.SupercompactAt I a.delta := spec.delta.symm ▸ sc
  exact start_with_parameter_internal C enum onto real.toData sc'
    (fun na => middle_zfc C na real.toRankData st) real.upper
    v (fun i => param_low C real.toRankData (spec.lam.symm ▸ base) (tv i))

end UltimateL.CoveringInternal
