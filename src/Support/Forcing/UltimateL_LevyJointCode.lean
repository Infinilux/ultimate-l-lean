import UltimateL_MatchRealFragments

/-! # A real coding an accepted bounded filter together with a target real -/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro

universe u
section Coding
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem countable_adjoin {ω T x : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet T) (small : M.CardinalLessOrEqual I T ω)
    (sub : M.MemberSubset x T) :
    ∃ S, M.TransitiveSet S ∧ M.CardinalLessOrEqual I S ω ∧ M.MemberSubset T S ∧ M.mem x S := by
  obtainₛ S,add := ⟪T ∪ {x}⟫
  refine ⟨S,?_,ZF.countable_insert_l I Z hw small add,fun a ha => (add a).mpr (.inl ha),
    (add x).mpr (.inr rfl)⟩
  intro a ha b hb
  exact (add b).mpr (.inl (((add a).mp ha).elim (fun h => tr a h b hb) (fun eq => sub b (eq ▸ hb))))

/-- The rooted code determines the actual ordered pair of subsets. This
does not identify any new set with an old checked set. -/
theorem joint_code_of_countable_subsets {ω T x y : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet T) (small : M.CardinalLessOrEqual I T ω)
    (sx : M.MemberSubset x T) (sy : M.MemberSubset y T) :
    ∃ b p, KPair_d M p x y ∧ Rc_read_d I ω b p := by
  obtain ⟨A,ta,sa,tA,xA⟩ := countable_adjoin Z hw tr small sx
  obtain ⟨B,tb,sb,AB,yB⟩ := countable_adjoin Z hw ta sa (fun a ha => tA a (sy a ha))
  have xB := AB x xA
  obtain ⟨p,pp₀⟩ := I.total x y
  have pp : KPair_d M p x y := (prep_kpair_iff_l Z.1 I _ _ _).mp pp₀
  obtain ⟨s,t,hs,ht,pr⟩ := pp
  obtain ⟨C,tc,sc,BC,sC⟩ := countable_adjoin Z hw tb sb
    (fun z hz => (((hs z).mp hz).symm ▸ xB : M.mem z B))
  obtain ⟨D,td,sd,CD,tD⟩ := countable_adjoin Z hw tc sc
    (fun z hz => ((ht z).mp hz).elim (fun eq => eq.symm ▸ BC x xB) (fun eq => eq.symm ▸ BC y yB))
  obtain ⟨F,tf,sf,_,pF⟩ := countable_adjoin Z hw td sd
    (fun z hz => ((pr z).mp hz).elim (fun eq => eq.symm ▸ CD s sC) (fun eq => eq.symm ▸ tD))
  obtain ⟨b,code⟩ := rc_read_exists_l Z hw tf pF sf
  exact ⟨b,p,⟨s,t,hs,ht,pr⟩,code⟩

/-- A full submodel containing the joint code contains both original
objects, not merely a decoded graph with standard digits. -/
theorem joint_code_pull {N : Structure.{u}} (ZN : N.Models ZF) (f : FullMap N M)
    {ω b : N.Domain} (hw : N.IsOmega ω) {p x y : M.Domain}
    (pair : KPair_d M p x y) (read : Rc_read_d I (f.map ω) (f.map b) p) :
    ∃ x' y', f.map x' = x ∧ f.map y' = y := by
  obtain ⟨q,_,eq⟩ := rc_read_pull_l ZN Z f.map f.inj f.full hw read
  subst p
  obtain ⟨s,t,hs,ht,hp⟩ := pair
  obtain ⟨s',_,es⟩ := (f.full q s).mp ((hp s).mpr (.inl rfl))
  obtain ⟨t',_,et⟩ := (f.full q t).mp ((hp t).mpr (.inr rfl))
  obtain ⟨x',_,ex⟩ := (f.full s' x).mp (es.symm ▸ (hs x).mpr rfl)
  obtain ⟨y',_,ey⟩ := (f.full t' y).mp (et.symm ▸ (ht y).mpr (.inr rfl))
  exact ⟨x',y',ex,ey⟩

end Coding

variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "ZE" => preserves_zf_l (ct_order_l Z w.carrier w.order) Z w.generic
variable (a : CountablePresentation c.C w.order w.generic)

/-- Code a visible bounded set and a prescribed real together in the
actual tower extension. A small-extension capture theorem may then
capture the *one* code, rather than separately choosing unrelated
extensions for the two components. -/
theorem tower_joint_code {β W : c.M.Domain}
    (rβ : c.M.mem β c.δ) (rank : V_d I β W)
    {H r : E.Domain} (hH : E.MemberSubset H (a.e.map W))
    (hr : E.MemberSubset r (a.e.map W)) :
    ∃ b p, KPair_d E p H r ∧
      Rc_read_d (kp_pair_l (ZF.modelsKP ZE)) (a.e.map c.w) b p := by
  have hw := image_omega_kp_l a.e.map a.e.inj a.e.full Z (ZF.modelsKP ZE) c.omega
  have tr := image_transitive_l a.e.map a.e.full (v_transitive_l I rank)
  obtain ⟨R,br⟩ := baire_exists_l I Z c.omega
  have Ω := (countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a br).1
  have eq := Ω.eq_l ZE.1 hw
  have small := tower_bounded_rank_countable c w a rβ rank
  exact joint_code_of_countable_subsets ZE hw tr (eq ▸ small) hH hr

/-- A filter on any bounded ground carrier and any actual tower real
can be captured as one rooted code. In particular the prescribed
real need not already belong to a checked ground set. -/
theorem tower_filter_and_real_code {Q : c.M.Domain} (smallQ : c.M.mem Q w.V)
    {H r : E.Domain} (hH : E.MemberSubset H (a.e.map Q))
    (hr : Fn0_d (a.e.map c.w) (a.e.map c.w) r) :
    ∃ b p, KPair_d E p H r ∧
      Rc_read_d (kp_pair_l (ZF.modelsKP ZE)) (a.e.map c.w) b p := by
  have wd := c.woodin
  obtain ⟨ω,_,how,above,reg,_,_,_⟩ := wd
  have lim := reg.isLimitOrdinal
  have hwV := ZF.v_ordinal_mem_l I Z w.rank (how.eq_l Z.1 c.omega ▸ above)
  obtain ⟨D,pr⟩ := ZF.exists_cartesianProduct Z I c.w c.w
  have dV := ZF.v_product_mem_l I Z w.rank lim hwV hwV pr
  obtain ⟨Y,yV,py⟩ := sc_v_pair_l (ZF.modelsKP Z) lim w.rank Q D smallQ dV
  obtain ⟨β,W,bδ,rW,yW⟩ := (ZF.v_limit_mem_l I Z w.rank lim.2.2 Y).mp yV
  have tr := v_transitive_l I rW
  have tq := tr Y yW Q ((py Q).mpr (.inl rfl))
  have td := tr Y yW D ((py D).mpr (.inr rfl))
  have move := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    a.e.map a.e.inj a.e.full pr
  refine tower_joint_code c w a bδ rW (fun x hx => ?_) (fun x hx => ?_)
  · exact image_transitive_l a.e.map a.e.full tr (a.e.map Q) (a.e.mem.mpr tq) x (hH x hx)
  · exact image_transitive_l a.e.map a.e.full tr (a.e.map D) (a.e.mem.mpr td) x
      ((move x).mpr (hr.1 x hx))

#print axioms tower_filter_and_real_code
#print axioms joint_code_pull

end UltimateL.Sealing.Levy
