namespace StructuralPNP
open ComplexityTheory

/-- Exact composition with the actual projected solver. IsPolyTime is
a property of a function (existence of a machine), not a bound on
the running time of a particular Lean implementation. -/
def ProjectedUniformCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, geoFeasible (encode x) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => projectedGeneralSAT (encode x))

theorem projected_polytime_agrees (encode : List Bool → List (RClause Nat)) :
    IsPolyTime (fun x => projectedGeneralSAT (encode x)) ↔
    IsPolyTime (fun x => paperReuseGeneralSAT (encode x)) := by
  have he : (fun x => projectedGeneralSAT (encode x)) =
      (fun x => paperReuseGeneralSAT (encode x)) :=
    funext (fun x => projected_agrees_original (encode x))
  rw [he]

theorem projected_certificate_iff_geo :
    ProjectedUniformCertificate ↔ GeoUniformCertificate := by
  have he (encode : List Bool → List (RClause Nat)) :
      (fun x => projectedGeneralSAT (encode x)) =
        (fun x => adaptiveGeneralSAT (encode x)) :=
    funext (fun x => (projected_agrees_original (encode x)).trans
      (adaptive_agrees_with_original (encode x)).symm)
  constructor
  · intro h p R hR
    obtain ⟨encode,hc,ht⟩ := h p R hR
    rw [he encode] at ht
    exact ⟨encode,hc,ht⟩
  · intro h p R hR
    obtain ⟨encode,hc,ht⟩ := h p R hR
    rw [← he encode] at ht
    exact ⟨encode,hc,ht⟩

theorem projected_final_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, geoFeasible (encode x) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => projectedGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (projected_geometric_exact (encode x)).trans (hc x)

theorem PNP_FROM_PROJECTED_CERTIFICATE (h : ProjectedUniformCertificate) :
    P = NP := by
  apply final_collapse_iff.mpr
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact projected_final_transport p R encode hc ht

/-- Necessity only: assuming P=NP gives a polynomial decision D.
The constant-formula encoder below uses D itself, so it is NOT
an independent reduction or a construction of a SAT breakthrough. -/
theorem projected_certificate_of_pnp (h : P = NP) :
    ProjectedUniformCertificate := by
  intro p R hR
  obtain ⟨D,ht,hc⟩ := final_integrated_complexity_iff.mp h p R hR
  let encode : List Bool → List (RClause Nat) :=
    fun x => if D x then [] else [[]]
  have htrue : projectedGeneralSAT [] = true := by decide
  have hfalse : projectedGeneralSAT [[]] = false := by decide
  have he : (fun x => projectedGeneralSAT (encode x)) = D := by
    funext x
    cases hd : D x <;> simp [encode,hd,htrue,hfalse]
  refine ⟨encode,?_,?_⟩
  · intro x
    rw [← projected_geometric_exact (encode x)]
    change (fun y => projectedGeneralSAT (encode y)) x = true ↔ _
    rw [he]
    exact hc x
  · rw [he]
    exact ht

theorem FINAL_PNP_IFF_PROJECTED_CERTIFICATE :
    P = NP ↔ ProjectedUniformCertificate :=
  ⟨projected_certificate_of_pnp,PNP_FROM_PROJECTED_CERTIFICATE⟩

#print axioms projected_polytime_agrees
#print axioms projected_certificate_iff_geo
#print axioms projected_final_transport
#print axioms PNP_FROM_PROJECTED_CERTIFICATE
#print axioms projected_certificate_of_pnp
#print axioms FINAL_PNP_IFF_PROJECTED_CERTIFICATE
end StructuralPNP
