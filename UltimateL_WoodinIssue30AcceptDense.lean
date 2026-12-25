import UltimateL_WoodinIssue30PrescribedInterval
/-! # Hit a specified bounded condition while preserving the exact W-prefix. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing

theorem prescribe (hw : M.IsOmega w) (q : OnStages Φ)
    {α P γ Kb Pb Ub p r : D.left.Domain} {H : M.Domain}
    (front : s.Front α P H) (gl : D.left.mem γ s.stages.l)
    (bounded : Standard s.native D.wLeft γ Kb Pb Ub) (rp : D.left.mem r Pb)
    (hp : M.mem p.val H)
    (match' : ∀ d, D.left.mem d P → D.left.MemberSubset d r → D.left.MemberSubset d p) :
    ∃ β P' H', s.Front β P' H' ∧ D.left.mem α β ∧
      (∀ a, M.mem a H ↔ M.mem a P.val ∧ M.mem a H') ∧ M.mem r.val H' := by
  obtain ⟨old,l,orig⟩ := front
  obtain ⟨u,au,gu,lu,_⟩ := s.room old.1 gl l l
  obtain ⟨v,uv⟩ := s.later u
  obtain ⟨t,vt⟩ := s.later v
  have ut := (v_ordinal_l (kp_pair_l s.native) t.rank).transitive _ vt _ uv
  let e := s.levelMap hw q t
  let n := s.levelOmega hw q t
  let z := ZFC.models_zf_l (s.level_zfc hw q t)
  let U := s.slice hw q t u ut
  let V' := s.slice hw q t v vt
  let κ := s.localHeight hw q t u ut
  obtain ⟨d,Ka,Pa,Ua,rfl,rfl,base,gen⟩ := s.open_prefix hw q t u ut old au
  obtain ⟨Kc,Pc,Uc,high⟩ := levy_exists z n κ
  have sh := (s.level_rich hw q t).standard (s.level_zfc hw q t) s.native high
  have inc := bounded.subset sh ((v_ordinal_l (kp_pair_l s.native) u.rank).transitive γ gu)
  obtain ⟨a,ha,rfl⟩ := (e.full Pa p).mp (old.2.1 _ hp)
  obtain ⟨b,hb,rfl⟩ := (e.full Pc r).mp (inc r rp)
  obtain ⟨Y,ys,read⟩ := (s.interpret_table hw q t u ut Pa H old.2.1).mp (s.raise_table q l u lu orig)
  have match'' (x : (s.localGround hw q t).Domain) (hx : (s.localGround hw q t).mem x Pa)
      (xb : (s.localGround hw q t).MemberSubset x b) : (s.localGround hw q t).MemberSubset x a :=
    (image_subset_iff_l e.map e.inj e.full).mp
      (match' (e.map x) (e.mem.mpr hx) ((image_subset_iff_l e.map e.inj e.full).mpr xb))
  obtain ⟨g,live,gg,same,hit⟩ := U.prescribed_interval V' uv (s.local_cut hw q t u ut v uv)
    base high gen au ys (fun p => (read p).symm) (q:=a) hp hb match''
  obtain ⟨H',sub',tab,eq⟩ := s.trace_filter hw q t v vt
    (A:=Pc) (fun _ h => (gg.proper _ h).1) live
  have E : g = (fun p : (s.localGround hw q t).Domain => M.mem p.val H') :=
    funext fun p => propext (eq p)
  subst g
  have new := s.close_prefix hw q t (a:=κ) u.below high gg sub'
  refine ⟨u.height,e.map Pc,H',⟨new,v,tab⟩,au,?_,hit⟩
  intro x
  by_cases hx : M.mem x Pa.val
  · exact same ⟨x,s.transitive_level t _ Pa.property _ hx⟩
  · exact iff_of_false (fun h => hx (old.2.1 x h)) (fun h => hx h.1)

theorem accept (hw : M.IsOmega w) (q : OnStages Φ)
    (tasks : Schedulable s.native D.wLeft s.stages.l)
    {A B S P α p E : D.left.Domain} {H : M.Domain}
    (whole : Standard s.native D.wLeft s.stages.l A B S)
    (front : s.Front α P H) (hp : M.mem p.val H) (dense : DenseFrom B E p) :
    ∃ β P' H', s.Front β P' H' ∧ D.left.mem α β ∧
      (∀ a, M.mem a H ↔ M.mem a P.val ∧ M.mem a H') ∧
      ∃ r : D.left.Domain, D.left.mem r E ∧ M.mem r.val H' := by
  obtain ⟨bounded,project⟩ := tasks A B S whole
  obtain ⟨X,R,low,gen⟩ := front.1.2.2
  have pp : D.left.mem p P := front.1.2.1 _ hp
  obtain ⟨F,Fd,read⟩ := project α front.1.1 X P R low p pp E dense
  obtain ⟨z,gz,zf⟩ := gen.meets p hp F ((dense_from low pp).mp Fd)
  obtain ⟨r,rb,re,m⟩ := read z zf
  obtain ⟨γ,gl,Kc,Pc,Uc,small,rc⟩ := bounded r rb
  obtain ⟨β,P',H',new,ab,cut,hit⟩ := s.prescribe hw q front gl small rc (p:=z) gz m
  exact ⟨β,P',H',new,ab,cut,r,re,hit⟩

end SmallFactor
#print axioms SmallFactor.accept
#print axioms SmallFactor.prescribe
end UltimateL.Intro.WeakCollapse.Steel66
